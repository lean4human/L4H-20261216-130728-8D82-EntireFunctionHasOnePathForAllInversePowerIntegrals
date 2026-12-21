import LatticeEnergy
import Target

open Filter MeasureTheory
open scoped ENNReal

namespace LogPath

noncomputable def weight (f : ℂ → ℂ) (x : ℂ) : ℝ := Real.log (max 1 ‖f x‖)

def Growth (u : ℂ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ R : ℝ in atTop, ∃ z : ℂ, ‖z‖ = R ∧ a * Real.log R ≤ u z

def Arc (u : ℂ → ℝ) (b : ℝ) (x y : ℂ) (l : ℝ) : Prop :=
  0 ≤ l ∧ ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = x ∧ γ l = y ∧
    (∀ r s, 0 ≤ r → r ≤ s → s ≤ l →
      eVariationOn γ (Set.Icc r s) = ENNReal.ofReal (s-r)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) l, b ≤ u (γ t)

def Short (u : ℂ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x z : ℂ, 0 < u x → 2 * u x ≤ u z →
    ∃ y : ℂ, ∃ l : ℝ, Arc u (u x / 4) x y l ∧ 2 * u x ≤ u y ∧ l ≤ C * ‖z-x‖

def Escape (f : ℂ → ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, Continuous γ ∧
      Tendsto (fun t ↦ ‖γ t‖) atTop atTop ∧
      erdos514IsArcLengthParametrized γ ∧
      ∀ exponent : ℝ, 0 < exponent →
        (∫⁻ t in Set.Ici (0 : ℝ), (ENNReal.ofReal (Real.rpow ‖f (γ t)‖ exponent))⁻¹) < ∞

end LogPath

/- The successive arc construction follows Lewis, Rossi and Weitsman, Section 3,
and ElonSG's conditional reduction in Lean4Human issue 3, checked 2026-12-21.
https://github.com/lean4human/L4H-20261216-130728-8D82-EntireFunctionHasOnePathForAllInversePowerIntegrals/issues/3#issuecomment-7791420804
-/

open Set
open scoped ENNReal

namespace LogPath

def UnitOn (γ : ℝ → ℂ) (l : ℝ) := ∀ r s, 0 ≤ r → r ≤ s → s ≤ l →
  eVariationOn γ (Icc r s) = ENNReal.ofReal (s-r)

noncomputable def splice (γ δ : ℝ → ℂ) (l t : ℝ) : ℂ :=
  if t ≤ l then γ t else δ (t-l)

theorem splice_left {γ δ : ℝ → ℂ} {l t : ℝ} (ht : t ≤ l) : splice γ δ l t = γ t :=
  by simp [splice, ht]

theorem splice_right {γ δ : ℝ → ℂ} {l t : ℝ} (e : γ l = δ 0) (ht : l ≤ t) :
    splice γ δ l t = δ (t-l) := by
  rcases ht.eq_or_lt with rfl | h
  · rw [splice_left le_rfl, sub_self, e]
  · simp [splice,not_le.mpr h]

theorem continuous_splice {γ δ : ℝ → ℂ} {l : ℝ}
    (hc : Continuous γ) (hd : Continuous δ) (e : γ l = δ 0) :
    Continuous (splice γ δ l) := by
  exact hc.if_le (hd.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    (by intro t ht; change t = l at ht; subst t; simpa using e)

theorem variation_shift (δ : ℝ → ℂ) (l r s : ℝ) :
    eVariationOn (fun t => δ (t-l)) (Icc r s) = eVariationOn δ (Icc (r-l) (s-l)) := by
  let p := fun t : ℝ => t-l
  have hp : Monotone p := fun a b h => by dsimp [p]; linarith
  have eq : p '' Icc r s = Icc (r-l) (s-l) := by
    ext t
    constructor
    · rintro ⟨x,⟨a,b⟩,rfl⟩
      exact ⟨hp a,hp b⟩
    · rintro ⟨a,b⟩
      exact ⟨t+l,⟨by linarith,by linarith⟩,add_sub_cancel_right _ _⟩
  exact (eVariationOn.comp_eq_of_monotoneOn δ p (hp.monotoneOn (Icc r s))).trans
    (congrArg (eVariationOn δ) eq)

theorem unit_splice {γ δ : ℝ → ℂ} {l m : ℝ} (hγ : UnitOn γ l)
    (hδ : UnitOn δ m) (e : γ l = δ 0) : UnitOn (splice γ δ l) (l+m) := by
  intro r s hr h hs
  have left (t : ℝ) (hrt : r ≤ t) (ht : t ≤ l) :
      eVariationOn (splice γ δ l) (Icc r t) = ENNReal.ofReal (t-r) :=
    (eVariationOn.congr (g:=γ) (s:=Icc r t) (fun _ ha => splice_left (ha.2.trans ht))).trans
      (hγ r t hr hrt ht)
  have right (t : ℝ) (ht : l ≤ t) (hts : t ≤ s) :
      eVariationOn (splice γ δ l) (Icc t s) = ENNReal.ofReal (s-t) := by
    have he : EqOn (splice γ δ l) (fun a => δ (a-l)) (Icc t s) :=
      fun _ ha => splice_right e (ht.trans ha.1)
    rw [eVariationOn.congr he, variation_shift, hδ _ _ (by linarith) (by linarith)
      (by linarith), sub_sub_sub_cancel_right]
  rcases le_total s l with sl | ls
  · exact left s h sl
  rcases le_total l r with lr | rl
  · exact right r lr h
  have hspl := eVariationOn.Icc_add_Icc (splice γ δ l) rl ls (mem_univ l)
  simp only [univ_inter] at hspl
  rw [← hspl, left _ rl le_rfl, right _ le_rfl ls,
    ← ENNReal.ofReal_add (sub_nonneg.mpr rl) (sub_nonneg.mpr ls)]
  congr 1
  ring

theorem arc_join {u : ℂ → ℝ} {b l m : ℝ} {x y z : ℂ} (h : Arc u b x y l)
    (g : Arc u b y z m) : Arc u b x z (l+m) := by
  obtain ⟨hl,γ,hγ,rfl,hend,vγ,bγ⟩ := h
  obtain ⟨hm,δ,hδ,hstart,rfl,vδ,bδ⟩ := g
  have e := hend.trans hstart.symm
  refine ⟨add_nonneg hl hm,splice γ δ l,continuous_splice hγ hδ e,splice_left hl,
    ?_,unit_splice vγ vδ e,?_⟩
  · rw [splice_right e (by linarith : l ≤ l+m),add_sub_cancel_left]
  · rintro t ⟨a,c⟩
    rcases le_total t l with ht | ht
    · rw [splice_left ht]
      exact bγ _ ⟨a,ht⟩
    · rw [splice_right e ht]
      exact bδ _ ⟨by linarith,by linarith⟩

end LogPath

/- The doubling construction follows Lewis, Rossi and Weitsman, Section 3,
and ElonSG's reduction at
https://github.com/lean4human/L4H-20261216-130728-8D82-EntireFunctionHasOnePathForAllInversePowerIntegrals/issues/3#issuecomment-7791420804
(checked 2026-12-21). Choosing a nearest comparison point gives one sequence
whose length bound can be tested against every growth exponent. -/

open Set Filter
open scoped ENNReal Topology
noncomputable section

namespace LogPath

structure Pieces (u : ℂ → ℝ) where
  C : ℝ
  Cpos : 1 ≤ C
  x : ℕ → ℂ
  l : ℕ → ℝ
  g : ℕ → ℝ → ℂ
  pos : ∀ i, 0 < u (x i)
  double : ∀ i, 2 * u (x i) ≤ u (x (i+1))
  len : ∀ i z, 2 * u (x i) ≤ u z → l i ≤ C * ‖z - x i‖
  nonneg : ∀ i, 0 ≤ l i
  cont : ∀ i, Continuous (g i)
  start : ∀ i, g i 0 = x i
  finish : ∀ i, g i (l i) = x (i+1)
  unit : ∀ i, UnitOn (g i) (l i)
  good : ∀ i t, t ∈ Icc (0 : ℝ) (l i) → u (x i) / 4 ≤ u (g i t)

variable {u : ℂ → ℝ}

theorem Growth.unbounded (hg : Growth u) (A : ℝ) : ∃ z : ℂ, A ≤ u z := by
  obtain ⟨R,⟨z,_,hz⟩,hR⟩ := ((hg 1 one_pos).and (eventually_ge_atTop (Real.exp A))).exists
  exact ⟨z, by simpa only [one_mul] using
    (show A ≤ 1 * Real.log R by rw [one_mul]; exact (Real.le_log_iff_exp_le
      ((Real.exp_pos A).trans_le hR)).mpr hR).trans hz⟩

theorem exists_pieces (hu : Continuous u) (hg : Growth u) (hs : Short u) :
    Nonempty (Pieces u) := by
  obtain ⟨C,hC,hh⟩ := hs
  let P := {x : ℂ // 0 < u x}
  have step (x : P) : ∃ (y : P) (l : ℝ) (g : ℝ → ℂ),
      2 * u x.val ≤ u y.val ∧
      (∀ z, 2 * u x.val ≤ u z → l ≤ C * ‖z - x.val‖) ∧
      0 ≤ l ∧ Continuous g ∧ g 0 = x.val ∧ g l = y.val ∧ UnitOn g l ∧
      ∀ t ∈ Icc (0 : ℝ) l, u x.val / 4 ≤ u (g t) := by
    let S := {z : ℂ | 2 * u x.val ≤ u z}
    have hS : IsClosed S := isClosed_le continuous_const hu
    have hn : S.Nonempty := hg.unbounded _
    obtain ⟨z,hz,hd⟩ := hS.exists_infDist_eq_dist hn x.val
    obtain ⟨y,l,⟨hl,g,hg',h0,h1,hv,hb⟩,hy,hlen⟩ := hh x.val z x.property hz
    refine ⟨⟨y,lt_of_lt_of_le (mul_pos (by norm_num) x.property) hy⟩,l,g,hy,?_,
      hl,hg',h0,h1,hv,hb⟩
    intro w hw
    apply hlen.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z, dist_comm w, ← hd]
    exact Metric.infDist_le_dist_of_mem hw
  choose next length path spec using step
  obtain ⟨x,hx⟩ := hg.unbounded 1
  let a : P := ⟨x,zero_lt_one.trans_le hx⟩
  let X := fun n : ℕ => next^[n] a
  have suc (n : ℕ) : X (n+1) = next (X n) := Function.iterate_succ_apply' next n a
  refine ⟨⟨C,hC,fun n => (X n).val,fun n => length (X n),fun n => path (X n),
    fun n => (X n).property,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    rw [suc]
    exact (spec (X i)).1
  · exact fun i => (spec (X i)).2.1
  · exact fun i => (spec (X i)).2.2.1
  · exact fun i => (spec (X i)).2.2.2.1
  · exact fun i => (spec (X i)).2.2.2.2.1
  · intro i
    rw [suc]
    exact (spec (X i)).2.2.2.2.2.1
  · exact fun i => (spec (X i)).2.2.2.2.2.2.1
  · exact fun i => (spec (X i)).2.2.2.2.2.2.2

namespace Pieces
variable (p : Pieces u)

def b : ℕ → ℝ
  | 0 => 0
  | n+1 => b n + p.l n

@[simp] theorem b_zero : p.b 0 = 0 := rfl

theorem b_succ (n : ℕ) : p.b (n+1) = p.b n + p.l n := rfl

theorem b_mono : Monotone p.b := monotone_nat_of_le_succ fun i => by
  rw [p.b_succ]
  exact le_add_of_nonneg_right (p.nonneg i)

theorem b_nonneg (n : ℕ) : 0 ≤ p.b n := p.b_mono (Nat.zero_le n)

theorem weight_le (n : ℕ) : (n : ℝ) * u (p.x 0) ≤ u (p.x n) := by
  have h : ((n : ℝ)+1) * u (p.x 0) ≤ u (p.x n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have hn : 0 ≤ (n : ℝ) * u (p.x 0) := mul_nonneg (by positivity) (p.pos 0).le
      linarith [p.double n]
  linarith [p.pos 0]

theorem weight_top : Tendsto (fun n => u (p.x n)) atTop atTop :=
  tendsto_atTop_mono p.weight_le (tendsto_natCast_atTop_atTop.atTop_mul_const (p.pos 0))

theorem lift_norm {A : Type} {l : Filter A} (hu : Continuous u) (z : A → ℂ)
    (ht : Tendsto (fun a => u (z a)) l atTop) : Tendsto (fun a => ‖z a‖) l atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) M).bddAbove_image hu.continuousOn
  filter_upwards [ht.eventually (eventually_gt_atTop B)] with a ha
  by_contra! h
  have hm : z a ∈ Metric.closedBall (0 : ℂ) M := by simpa [Metric.mem_closedBall] using h.le
  exact (not_le.mpr ha) (hB ⟨_,hm,rfl⟩)

theorem dist_le (i : ℕ) : dist (p.x (i+1)) (p.x i) ≤ p.l i := by
  have h := eVariationOn.edist_le (p.g i) (s:=Icc 0 (p.l i))
    (right_mem_Icc.mpr (p.nonneg i)) (left_mem_Icc.mpr (p.nonneg i))
  rw [p.start,p.finish,p.unit i 0 _ le_rfl (p.nonneg i) le_rfl,sub_zero,edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (p.nonneg i)).mp h

theorem norm_le_norm_add_dist (x y : ℂ) : ‖x‖ ≤ ‖y‖ + dist x y := by
  simpa only [dist_zero_right,add_comm] using dist_triangle x y (0 : ℂ)

theorem x_le (i : ℕ) : ‖p.x i‖ ≤ p.b i + ‖p.x 0‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [p.b_succ]
    linarith [norm_le_norm_add_dist (p.x (i+1)) (p.x i),p.dist_le i]

theorem b_top (hu : Continuous u) : Tendsto p.b atTop atTop := by
  have h := lift_norm hu p.x p.weight_top
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (M + ‖p.x 0‖))] with i hi
  linarith [p.x_le i]

end Pieces
end LogPath

end

open Set Filter
open scoped ENNReal Topology
noncomputable section

namespace LogPath.Pieces

variable {u : ℂ → ℝ} (p : Pieces u)

def part : ℕ → ℝ → ℂ
  | 0 => fun _ => p.x 0
  | n+1 => splice (part n) (p.g n) (p.b n)

theorem part_end (n : ℕ) : p.part n (p.b n) = p.x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [part,p.b_succ,splice_right (ih.trans (p.start n).symm)
      (le_add_of_nonneg_right (p.nonneg n)),add_sub_cancel_left,p.finish]

theorem part_cont (n : ℕ) : Continuous (p.part n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_splice ih (p.cont n) ((p.part_end n).trans (p.start n).symm)

theorem part_unit (n : ℕ) : UnitOn (p.part n) (p.b n) := by
  induction n with
  | zero =>
    intro r s hr h hs
    rw [p.b_zero] at hs
    have hr' : r = 0 := by linarith
    have hs' : s = 0 := by linarith
    simp [hr',hs']
  | succ n ih =>
    exact unit_splice ih (p.unit n) ((p.part_end n).trans (p.start n).symm)

theorem stable {n m : ℕ} {t : ℝ} (hm : n ≤ m) (ht : t ≤ p.b n) :
    p.part m t = p.part n t := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [part,splice_left (ht.trans (p.b_mono hm)),ih]

variable (hu : Continuous u)

def curve (p : Pieces u) (hu : Continuous u) (t : ℝ) :=
  p.part ((p.b_top hu).eventually (eventually_ge_atTop t)).exists.choose t

theorem curve_eq {n : ℕ} {t : ℝ} (ht : t ≤ p.b n) :
    p.curve hu t = p.part n t := by
  let H := ((p.b_top hu).eventually (eventually_ge_atTop t)).exists
  change p.part H.choose t = _
  rcases le_total n H.choose with h | h
  · exact p.stable h ht
  · exact (p.stable h H.choose_spec).symm

theorem curve_cont : Continuous (p.curve hu) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨n,hn⟩ := ((p.b_top hu).eventually (eventually_gt_atTop t)).exists
  refine (p.part_cont n).continuousAt.congr ?_
  filter_upwards [gt_mem_nhds hn] with s hs
  exact (p.curve_eq hu hs.le).symm

theorem curve_unit : erdos514IsArcLengthParametrized (p.curve hu) := by
  intro r s hr h
  obtain ⟨n,hn⟩ := ((p.b_top hu).eventually (eventually_ge_atTop s)).exists
  have e : EqOn (p.curve hu) (p.part n) (Icc r s) := fun _ ht =>
    p.curve_eq hu (ht.2.trans hn)
  rw [eVariationOn.congr e]
  exact p.part_unit n r s hr h hn

theorem curve_good {n : ℕ} {t : ℝ} (ht : t ∈ Icc (p.b n) (p.b (n+1))) :
    u (p.x n) / 4 ≤ u (p.curve hu t) := by
  rw [p.curve_eq hu ht.2,part,splice_right ((p.part_end n).trans (p.start n).symm) ht.1]
  have hs := ht.2
  rw [p.b_succ] at hs
  exact p.good n _ ⟨sub_nonneg.mpr ht.1,by linarith⟩

include hu in
theorem cover {t : ℝ} (ht : 0 ≤ t) : ∃ n, t ∈ Icc (p.b n) (p.b (n+1)) := by
  have h : ∃ n, t < p.b n := ((p.b_top hu).eventually (eventually_gt_atTop t)).exists
  have h1 := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he,p.b_zero] at h1
    exact (not_lt.mpr ht h1).elim
  | succ n =>
    rw [he] at h1
    exact ⟨n,not_lt.mp (Nat.find_min h (show n < Nat.find h by omega)),h1.le⟩

theorem curve_escape : Tendsto (fun t => ‖p.curve hu t‖) atTop atTop := by
  apply lift_norm hu
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (p.weight_top.eventually (eventually_ge_atTop (4*M)))
  filter_upwards [eventually_gt_atTop (p.b N)] with t ht
  obtain ⟨n,hn⟩ := p.cover hu ((p.b_nonneg N).trans ht.le)
  have hle : N ≤ n := by
    by_contra! e
    exact (not_le.mpr ht) (hn.2.trans (p.b_mono e))
  linarith [p.curve_good hu hn,hN n hle]

end LogPath.Pieces

end

/- The common path follows Lewis, Rossi and Weitsman, Section 3, and ElonSG,
https://github.com/lean4human/L4H-20261216-130728-8D82-EntireFunctionHasOnePathForAllInversePowerIntegrals/issues/3#issuecomment-7791420804
(checked 2026-12-21). We sum the integrals directly over the individual arcs. -/

open Filter Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace LogPath
namespace Pieces
variable {u : ℂ → ℝ} (p : Pieces u)

theorem exp_len (hg : Growth u) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, p.l n ≤ D * Real.exp (a * u (p.x n)) := by
  let q (n : ℕ) := Real.exp (a * u (p.x n))
  have hq : Tendsto q atTop atTop :=
    Real.tendsto_exp_atTop.comp (p.weight_top.const_mul_atTop ha)
  have pos (n) : 0 < q n := Real.exp_pos _
  have hC : 0 < p.C := lt_of_lt_of_le zero_lt_one p.Cpos
  have hsq (n) : q n * q n ≤ q (n+1) := by
    unfold q
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (p.double n) ha.le]
  have hn : ∀ᶠ n in atTop, p.l n ≤ p.C * (q n + ‖p.x n‖) := by
    filter_upwards [hq.eventually (hg (2/a) (by positivity))] with n hn
    obtain ⟨z,hz,hzu⟩ := hn
    have he : 2/a * Real.log (q n) = 2 * u (p.x n) := by
      unfold q
      rw [Real.log_exp]
      field_simp
    rw [he] at hzu
    exact (p.len n z hzu).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le z (p.x n)).trans (by rw [hz])) hC.le)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.and (hq.eventually (eventually_ge_atTop (2*p.C+1))))
  let D := max 1 (‖p.x N‖ / q N)
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hb (n : ℕ) (h : N ≤ n) : ‖p.x n‖ ≤ D * q n := by
    induction n,h using Nat.le_induction with
    | base => exact (div_le_iff₀ (pos N)).mp (le_max_right _ _)
    | succ i hi ih =>
      have hqD : q i ≤ D * q i := le_mul_of_one_le_left (pos i).le hD
      calc
        ‖p.x (i+1)‖ ≤ ‖p.x i‖ + p.l i :=
          (norm_le_norm_add_dist _ _).trans (by gcongr; exact p.dist_le i)
        _ ≤ D * q i + p.C * (D * q i + D * q i) := by
          apply add_le_add ih
          exact (hN i hi).1.trans (mul_le_mul_of_nonneg_left (add_le_add hqD ih) hC.le)
        _ = D * ((2*p.C+1)*q i) := by ring
        _ ≤ D * q (i+1) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (hN i hi).2 (pos i).le).trans (hsq i)) hD'.le
  refine ⟨p.C * (1+D), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  refine (hN i hi).1.trans ?_
  change p.C * (q i + ‖p.x i‖) ≤ p.C * (1 + D) * q i
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb i hi)) hC.le

theorem piece_sum (hg : Growth u) {s : ℝ} (hs : 0 < s) :
    Summable (fun i => p.l i * Real.exp (-(u (p.x i) / 4 * s))) := by
  obtain ⟨D,hD,h⟩ := p.exp_len hg (s/8) (by positivity)
  let r := Real.exp (-(s/8 * u (p.x 0)))
  have hr : 0 < r := Real.exp_pos _
  have hlt : r < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (by positivity) (p.pos 0)))
  apply ((summable_geometric_of_lt_one hr.le hlt).mul_left D).of_norm_bounded_eventually_nat
  filter_upwards [h] with i hi
  rw [Real.norm_of_nonneg (mul_nonneg (p.nonneg i) (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le).trans ?_
  unfold r
  rw [mul_assoc,← Real.exp_add,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ hD.le
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (p.weight_le i) hs.le]

end Pieces

variable {f : ℂ → ℂ}

theorem continuous_weight (hc : Continuous f) : Continuous (weight f) :=
  (continuous_const.max hc.norm).log fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem inverse_estimate {z : ℂ} {A s : ℝ} (hA : 0 < A) (hz : A ≤ weight f z)
    (hs : 0 < s) :
    (ENNReal.ofReal (Real.rpow ‖f z‖ s))⁻¹ ≤ ENNReal.ofReal (Real.exp (-(A*s))) := by
  have hz' : 1 < ‖f z‖ := by
    by_contra! h
    simp [weight,max_eq_left h] at hz
    exact hA.not_ge hz
  have h0 : 0 < ‖f z‖ := zero_lt_one.trans hz'
  rw [weight,max_eq_right hz'.le] at hz
  change (ENNReal.ofReal (‖f z‖ ^ s))⁻¹ ≤ _
  rw [Real.rpow_def_of_pos h0, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hz hs.le)))

theorem path_integral (p : Pieces (weight f)) (hu : Continuous (weight f)) (hg : Growth (weight f))
    (s : ℝ) (hs : 0 < s) :
    (∫⁻ t in Ici (0 : ℝ), (ENNReal.ofReal (Real.rpow ‖f (p.curve hu t)‖ s))⁻¹) < ∞ := by
  let F := fun t => (ENNReal.ofReal (Real.rpow ‖f (p.curve hu t)‖ s))⁻¹
  let I := fun n => Icc (p.b n) (p.b (n+1))
  let a := fun n => p.l n * Real.exp (-(weight f (p.x n) / 4 * s))
  have hI : Ici (0 : ℝ) ⊆ ⋃ i, I i := fun _ ht => mem_iUnion.mpr (p.cover hu ht)
  have hpiece (i : ℕ) : (∫⁻ t in I i, F t) ≤ ENNReal.ofReal (a i) := by
    let c := Real.exp (-(weight f (p.x i) / 4 * s))
    have e : ∀ t ∈ I i, F t ≤ ENNReal.ofReal c := fun _ ht =>
      inverse_estimate (div_pos (p.pos i) (by norm_num)) (p.curve_good hu ht) hs
    apply (setLIntegral_mono (μ:=volume) (g:=fun _ => ENNReal.ofReal c) measurable_const e).trans
    rw [setLIntegral_const]
    change ENNReal.ofReal c * volume (Icc (p.b i) (p.b (i+1))) ≤ ENNReal.ofReal (p.l i * c)
    rw [Real.volume_Icc,p.b_succ,add_sub_cancel_left,ENNReal.ofReal_mul (p.nonneg i),mul_comm]
  apply lt_of_le_of_lt ((lintegral_mono_set (μ:=volume) (f:=F) hI).trans
    ((lintegral_iUnion_le I F).trans (ENNReal.tsum_le_tsum hpiece)))
  have hsum : Summable a := p.piece_sum hg hs
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (p.nonneg i) (Real.exp_pos _).le
  rw [← ENNReal.ofReal_tsum_of_nonneg ha hsum]
  exact ENNReal.ofReal_lt_top

theorem escape (f : ℂ → ℂ) (hc : Continuous f) (hg : Growth (weight f))
    (hs : Short (weight f)) : Escape f := by
  have hu := continuous_weight hc
  obtain ⟨p⟩ := exists_pieces hu hg hs
  exact ⟨p.curve hu,p.curve_cont hu,p.curve_escape hu,p.curve_unit hu,path_integral p hu hg⟩


end LogPath

namespace MonArc

noncomputable def point (n : ℕ) (p : Pt) : ℂ :=
  ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / (n : ℂ)

end MonArc

open Filter Metric Set
open scoped Topology

namespace LogPath

private lemma rotStep {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ}
    (hc : ∀ z, f (z * Complex.I) = c * f z) (hz : f 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, z * g z = f z) ∧
      ∀ z, g (z * Complex.I) = -Complex.I * c * g z := by
  let g := dslope f 0
  have hg : Differentiable ℂ g := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn
  have fac (z : ℂ) : z * g z = f z := by
    simpa [smul_eq_mul, g, hz] using sub_smul_dslope f 0 z
  have he (z : ℂ) (hne : z ≠ 0) : g (z * Complex.I) = -Complex.I * c * g z := by
    apply mul_left_cancel₀ (mul_ne_zero hne Complex.I_ne_zero)
    rw [fac, hc, ← fac z]
    calc
      c * (z * g z) = -(Complex.I * Complex.I) * (c * (z * g z)) := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by ring
  refine ⟨g, hg, fac, fun z => ?_⟩
  by_cases h : z = 0
  · subst z
    have h1 : Continuous (fun z : ℂ => g (z * Complex.I)) :=
      hg.continuous.comp (continuous_id.mul continuous_const)
    have h2 : Continuous (fun z : ℂ => -Complex.I * c * g z) :=
      continuous_const.mul hg.continuous
    apply tendsto_nhds_unique_of_eventuallyEq
      (h1.continuousWithinAt (s := {0}ᶜ) (x := 0))
      (h2.continuousWithinAt (s := {0}ᶜ) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with z hz'
    exact he z hz'
  · exact he z h

private lemma rotZero {f : ℂ → ℂ} {c : ℂ}
    (hc : ∀ z, f (z * Complex.I) = c * f z) (hn : c ≠ 1) : f 0 = 0 := by
  have h := hc 0
  rw [zero_mul] at h
  by_contra hne
  exact hn (mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm))

private lemma fourthFactor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hr : ∀ z, f (z * Complex.I) = f z) (hz : f 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = z^4 * g z := by
  obtain ⟨g, hg, fg, rg⟩ := rotStep hf (c := 1) (by simpa only [one_mul] using hr) hz
  obtain ⟨j,hj,fj,rj⟩ := rotStep hg rg (rotZero rg (by
    norm_num [Complex.ext_iff,Complex.mul_im,Complex.mul_re]))
  obtain ⟨k,hk,fk,rk⟩ := rotStep hj rj (rotZero rj (by
    norm_num [Complex.ext_iff,Complex.mul_im,Complex.mul_re]))
  obtain ⟨l,hl,fl,_⟩ := rotStep hk rk (rotZero rk (by
    norm_num [Complex.ext_iff,Complex.mul_im,Complex.mul_re]))
  refine ⟨l,hl,fun z => ?_⟩
  rw [← fg, ← fj, ← fk, ← fl]
  ring

private lemma quartic {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hr : ∀ z, f (z * Complex.I) = f z) (hz : f 0 = 0)
    {C : ℝ} (hc : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C)
    (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖f u‖ ≤ ‖u‖^4 * C := by
  obtain ⟨g,hg,fg⟩ := fourthFactor hf hr hz
  rw [fg, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := 1))
    (hg.differentiableOn.diffContOnCl_ball subset_rfl) ?_ ?_
  · intro z hm
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hm
    simpa [fg z, norm_mul, norm_pow, hm] using hc z hm
  · simpa [closure_ball _ one_ne_zero, mem_closedBall] using hu

private def cross (F : ℂ → ℂ) (t z : ℂ) : ℂ :=
  F (t+z) * F (t-z) * F (t+z*Complex.I) * F (t-z*Complex.I)

private lemma crossBound {F : ℂ → ℂ} (hf : Differentiable ℂ F) {M R : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ ≤ R+1 → ‖F z‖ ≤ M) {t u : ℂ} (ht : ‖t‖ ≤ R)
    (hu : ‖u‖ ≤ 1) : ‖cross F t u - F t^4‖ ≤ ‖u‖^4 * (M^4 + M^4) := by
  let H := fun z => cross F t z - F t^4
  have hd : Differentiable ℂ H := by
    unfold H cross
    fun_prop
  have hr (z : ℂ) : H (z * Complex.I) = H z := by
    simp only [H,cross,mul_assoc z, Complex.I_mul_I,mul_neg_one,sub_neg_eq_add]
    ring
  have hz : H 0 = 0 := by
    simp [H,cross]
    ring
  apply quartic hd hr hz _ _ hu
  intro z h
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · have hi : ‖z * Complex.I‖ = 1 := by simp [h]
    simp only [cross,norm_mul]
    have h1 := hb (t+z) ((norm_add_le _ _).trans (add_le_add ht h.le))
    have h2 := hb (t-z) ((norm_sub_le _ _).trans (add_le_add ht h.le))
    have h3 := hb (t+z*Complex.I) ((norm_add_le _ _).trans (add_le_add ht hi.le))
    have h4 := hb (t-z*Complex.I) ((norm_sub_le _ _).trans (add_le_add ht hi.le))
    change ‖F (t+z)‖ * ‖F (t-z)‖ * ‖F (t+z*Complex.I)‖ * ‖F (t-z*Complex.I)‖ ≤ M^4
    have hM := (norm_nonneg _).trans h1
    calc
      _ ≤ M*M*M*M := by gcongr
      _ = _ := by ring
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t (by linarith)) _

private lemma logGap {a b c d y : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (hy : 1 ≤ y) {E : ℝ} (he : 0 ≤ E) (hl : y^4 - a*b*c*d ≤ E) :
    4 * Real.log y - (Real.log a + Real.log b + Real.log c + Real.log d) ≤ E := by
  have hab := one_le_mul_of_one_le_of_one_le ha hb
  have habc := one_le_mul_of_one_le_of_one_le hab hc
  have hprod := one_le_mul_of_one_le_of_one_le habc hd
  have hp : 0 < a*b*c*d := by linarith
  have hq : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (pow_pos hq 4) hp)
  rw [Real.log_div (by positivity) hp.ne', Real.log_pow,
    Real.log_mul (by linarith : a*b*c ≠ 0) (by linarith : d ≠ 0),
    Real.log_mul (by linarith : a*b ≠ 0) (by linarith : c ≠ 0),
    Real.log_mul (by linarith : a ≠ 0) (by linarith : b ≠ 0)] at h
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at h
  apply h.trans
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hprod he]

private lemma weightsBound {F : ℂ → ℂ} (t u : ℂ) {E : ℝ} (he : 0 ≤ E)
    (hb : ‖cross F t u - F t^4‖ ≤ E) :
    4 * weight F t - (weight F (t+u) + weight F (t-u) +
      weight F (t+u*Complex.I) + weight F (t-u*Complex.I)) ≤ E := by
  unfold weight
  apply logGap (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) he
  rcases le_total 1 ‖F t‖ with ht | ht
  · rw [max_eq_right ht]
    have hl := (norm_sub_norm_le (F t^4) (cross F t u)).trans ((norm_sub_rev _ _).le.trans hb)
    simp only [cross,norm_pow,norm_mul] at hl
    refine le_trans (sub_le_sub_left ?_ _) hl
    gcongr <;> exact le_max_right _ _
  · rw [max_eq_left ht, one_pow]
    exact (sub_nonpos.mpr (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _))).trans he

private lemma combine {w₁ w₂ w₃ w₄ w₀ a b c d e A δ h K : ℝ}
    (ha : 0 < A) (hb : 4*w₀ - (w₁+w₂+w₃+w₄) ≤ h^4*K)
    (hc : h^2*K ≤ 2*δ*A) (hp : a+b+c+d = 4*e + 4*h^2)
    (hw : 0 < max 0 (2*w₀/A - 1 + δ*e)) :
    4 * max 0 (2*w₀/A - 1 + δ*e) ≤
    max 0 (2*w₁/A - 1 + δ*a) + max 0 (2*w₂/A - 1 + δ*b) +
    max 0 (2*w₃/A - 1 + δ*c) + max 0 (2*w₄/A - 1 + δ*d) := by
  have hw' : 0 < 2*w₀/A - 1 + δ*e := by
    exact (lt_max_iff.mp hw).resolve_left (lt_irrefl _)
  rw [max_eq_right hw'.le]
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
  have hh := mul_le_mul_of_nonneg_left hc (sq_nonneg h)
  field_simp
  linarith only [hb, hh, congrArg (fun x => δ*A*x) hp]

theorem mesh (F : ℂ → ℂ) (hf : Differentiable ℂ F) (A δ R : ℝ)
    (ha : 0 < A) (hd : 0 < δ) (_hr : 0 < R) :
    ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ t : ℂ, ‖t‖ ≤ R →
      let w := fun z : ℂ => max 0 (2 * weight F z / A - 1 + δ * ‖z‖^2)
      0 < w t → δ * ‖t‖^2 < 1 →
        4*w t ≤ w (t+h) + w (t-h) + w (t+h*Complex.I) + w (t-h*Complex.I) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℂ) (R+1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hb (t : ℂ) (ht : ‖t‖ ≤ R+1) : ‖F t‖ ≤ M := hM t (by simpa [mem_closedBall] using ht)
  let K := M^4 + M^4
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, h^2*K < 2*δ*A := by
    have hh : Continuous (fun h : ℝ => h^2*K) := by fun_prop
    exact hh.continuousAt.eventually (gt_mem_nhds (by simpa using mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hd) ha))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsmall,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with h hs hu hpos
  intro t ht w hw _
  have hp : 0 < h := hpos
  have hnorm : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hx := crossBound hf hb ht (u := h) (hnorm.le.trans hu.le)
  rw [hnorm] at hx
  have hweights := weightsBound t h (E := h^4 * (M^4 + M^4)) (by positivity) hx
  apply combine ha hweights hs.le _ hw
  rw [add_assoc (_ + _), parallelogram_law_with_norm ℝ,
    parallelogram_law_with_norm ℝ, norm_mul, Complex.norm_I, hnorm]
  ring

end LogPath

open Metric Set

namespace MonArc

private def closedSquare (r : ℕ) := {z : ℂ | |z.re| ≤ r ∧ |z.im| ≤ r}

private lemma box_boundary (r : ℕ) {z : ℂ} (hz : z ∈ frontier (closedSquare r)) :
    |z.re| ≤ r ∧ |z.im| ≤ r ∧ (|z.re| = r ∨ |z.im| = r) := by
  have hc : IsClosed (closedSquare r) :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  have h : z ∈ closedSquare r := hc.closure_eq ▸ frontier_subset_closure hz
  refine ⟨h.1,h.2,?_⟩
  by_contra! hn
  have ho : IsOpen {u : ℂ | |u.re| < r ∧ |u.im| < r} :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hsub : {u : ℂ | |u.re| < r ∧ |u.im| < r} ⊆ closedSquare r :=
    fun _ hu => ⟨hu.1.le,hu.2.le⟩
  exact hz.2 (interior_maximal hsub ho ⟨lt_of_le_of_ne h.1 hn.1,lt_of_le_of_ne h.2 hn.2⟩)

private lemma box_round {r : ℕ} {x : ℝ} (hx : |x| ≤ r) :
    -(r : ℤ) ≤ round x ∧ round x ≤ r ∧
    (|x| = r → round x = -(r : ℤ) ∨ round x = r) := by
  have he := abs_le.mp (abs_sub_round x)
  have hu := abs_le.mp hx
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have h' : (round x : ℝ) + 1 ≤ -(r : ℝ) := by
      exact_mod_cast (show round x + 1 ≤ -(r : ℤ) by omega)
    linarith
  · by_contra! h
    have h' : (r : ℝ) + 1 ≤ (round x : ℝ) := by
      exact_mod_cast (show (r : ℤ) + 1 ≤ round x by omega)
    linarith
  · intro h
    by_cases h0 : 0 ≤ x
    · right
      rw [abs_of_nonneg h0] at h
      have hx' : x = ((r : ℤ) : ℝ) := by simpa using h
      rw [hx',round_intCast]
    · left
      rw [abs_of_neg (lt_of_not_ge h0)] at h
      have hx' : x = Int.cast (R:=ℝ) (-(r : ℤ)) := by push_cast; linarith
      rw [hx']
      exact round_intCast _

private lemma box_lattice (n r : ℕ) {z : ℂ} (hz : z ∈ frontier (closedSquare r)) :
    ∃ p : Pt, shell n r p ∧
      ‖((n : ℂ)+z)/n - point n p‖ ≤ (n : ℝ)⁻¹ := by
  obtain ⟨hr,hi,hedge⟩ := box_boundary r hz
  obtain ⟨h₁,h₂,h₃⟩ := box_round hr
  obtain ⟨h₄,h₅,h₆⟩ := box_round hi
  refine ⟨((n : ℤ) + round z.re,round z.im), ?_, ?_⟩
  · simp only [shell,add_sub_cancel_left]
    exact ⟨h₁,h₂,h₄,h₅,hedge.elim (fun h => (h₃ h).elim Or.inl (fun e => Or.inr (Or.inl e)))
      (fun h => Or.inr (Or.inr (h₆ h)))⟩
  · unfold point
    rw [← sub_div,norm_div,Complex.norm_natCast,← one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [Complex.mul_re,Complex.mul_im] using
      (show |z.re - (round z.re : ℤ)| + |z.im - (round z.im : ℤ)| ≤ 1 by
        linarith [abs_sub_round z.re,abs_sub_round z.im])

theorem square (F : ℂ → ℂ) (hf : Differentiable ℂ F) (n r : ℕ) (hn : 0 < n) :
    ∃ p : Pt, shell n r p ∧ ∃ t : ℂ, ‖t - point n p‖ ≤ (n : ℝ)⁻¹ ∧
      LogPath.weight F 1 ≤ LogPath.weight F t := by
  let G : ℂ → ℂ := fun z => F (((n : ℂ)+z)/n)
  have hg : Differentiable ℂ G := by
    unfold G
    fun_prop
  have h₀ : (0 : ℂ) ∈ closedSquare r := by simp [closedSquare]
  have hb : Bornology.IsBounded (closedSquare r) := by
    apply (isBounded_closedBall (x := (0 : ℂ)) (r := (r : ℝ) + r)).subset
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 hz.2)
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb ⟨0,h₀⟩
    (show DiffContOnCl ℂ G (closedSquare r) from ⟨hg.differentiableOn,hg.continuous.continuousOn⟩)
  obtain ⟨p,hp,hclose⟩ := box_lattice n r hz
  refine ⟨p,hp,_,hclose,?_⟩
  have hm : ‖G 0‖ ≤ ‖G z‖ := hmax (subset_closure h₀)
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hzero : G 0 = F 1 := by simp [G,hne]
  rw [hzero] at hm
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le_max (le_refl _) hm)

end MonArc

namespace LogPath

open Set

theorem line_arc (u : ℂ → ℝ) (b : ℝ) (x y : ℂ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, b ≤ u (x + (t:ℂ)*(y-x))) :
    Arc u b x y ‖y-x‖ := by
  by_cases he : y = x
  · subst y
    simp only [sub_self,norm_zero]
    refine ⟨le_rfl, fun _ => x, continuous_const, rfl,rfl, ?_, ?_⟩
    · intro r s hr hrs hs
      have : r = s := by linarith
      subst r
      simp
    · intro t _
      simpa using h 0 (by simp)
  let d := (y-x) / (‖y-x‖ : ℂ)
  have hn : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hd : ‖d‖ = 1 := by simp [d,hn.ne']
  let γ := fun t : ℝ => x + (t:ℂ)*d
  have hi : Isometry γ := by
    apply Isometry.of_dist_eq
    intro a c
    simp only [γ,dist_eq_norm,add_sub_add_left_eq_sub,← sub_mul,← Complex.ofReal_sub,
      norm_mul,hd,mul_one,Complex.norm_real]
  refine ⟨hn.le, γ, hi.continuous, by simp [γ], ?_, ?_, ?_⟩
  · change x + (‖y-x‖ : ℂ)*d = y
    have hd' : (‖y-x‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show (‖y-x‖ : ℂ)*d = y-x from mul_div_cancel₀ _ hd']
    abel
  · intro r s _ _ _
    rw [← eVariationOn_id_Icc]
    simp only [eVariationOn, id_eq, hi.edist_eq]
  · intro t ht
    have ht' : t / ‖y-x‖ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg ht.1 hn.le, (div_le_one hn).mpr ht.2⟩
    have heq : γ t = x + ((t / ‖y-x‖ : ℝ) : ℂ)*(y-x) := by
      simp only [γ,d,Complex.ofReal_div]
      ring
    rw [heq]
    exact h _ ht'

theorem scale_arc (u : ℂ → ℝ) (b : ℝ) (x d p q : ℂ) (h : ∀ z : ℂ,
    ‖z-p‖ ≤ ‖q-p‖ → b ≤ u (x+d*z)) :
    Arc u b (x+d*p) (x+d*q) (‖d‖ * ‖q-p‖) := by
  rw [← norm_mul, mul_sub, ← add_sub_add_left_eq_sub (d*q) (d*p) x]
  apply line_arc
  intro t ht
  rw [show x + d*p + (t:ℂ) * (x+d*q-(x+d*p)) = x+d*(p+t*(q-p)) by ring]
  apply h
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

end LogPath

namespace MonArc

open LogPath

theorem point_e (n : ℕ) (p : Pt) :
    point n (east p) = point n p + ((n:ℝ)⁻¹:ℝ) := by
  simp only [point,east,Int.cast_add,Int.cast_one,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem point_w (n : ℕ) (p : Pt) :
    point n (west p) = point n p - ((n:ℝ)⁻¹:ℝ) := by
  simp only [point,west,Int.cast_sub,Int.cast_one,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem point_n (n : ℕ) (p : Pt) :
    point n (north p) = point n p + ((n:ℝ)⁻¹:ℝ) * Complex.I := by
  simp only [point,north,Int.cast_add,Int.cast_one,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem point_s (n : ℕ) (p : Pt) :
    point n (south p) = point n p - ((n:ℝ)⁻¹:ℝ) * Complex.I := by
  simp only [point,south,Int.cast_sub,Int.cast_one,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem near_dist (n : ℕ) {p q : Pt} (hpq : Near p q) :
    ‖point n q - point n p‖ = (n:ℝ)⁻¹ := by
  rcases hpq with rfl | rfl | rfl | rfl
  · rw [point_e,add_sub_cancel_left]
    simp
  · rw [point_w,sub_right_comm,sub_self,zero_sub,norm_neg]
    simp
  · rw [point_n,add_sub_cancel_left,norm_mul]
    simp
  · rw [point_s,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
    simp

theorem reachable_bound (n : ℕ) {w : Pt → ℝ} {k : ℕ} {p : Pt}
    (h : Reach w k p) : ‖point n p‖ ≤ k * (n:ℝ)⁻¹ := by
  induction h with
  | start => simp [point]
  | stay _ ih =>
    apply ih.trans
    exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (by positivity)
  | @step k p q _ hpq _ ih =>
    have he := norm_sub_le (point n q - point n p) (-point n p)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg,near_dist n hpq] at he
    push_cast
    linarith

theorem reachable_arc {n K : ℕ} {w : Pt → ℝ} {u : ℂ → ℝ} {b : ℝ}
    {x d : ℂ} (hs : ∀ p, Reach w K p → ∀ z : ℂ, ‖z-point n p‖ ≤ (n:ℝ)⁻¹ →
      b ≤ u (x+d*z)) (hmono : ∀ {i j : ℕ} {p}, Reach w i p → i ≤ j → Reach w j p)
    {k : ℕ} {p : Pt} (h : Reach w k p) (hk : k ≤ K) :
    ∃ l : ℝ, Arc u b x (x+d*point n p) l ∧ l ≤ ‖d‖ * (k * (n:ℝ)⁻¹) := by
  induction h with
  | start =>
    have h₀ := hs 0 (hmono Reach.start hk)
    have h1 := scale_arc u b x d (point n 0) (point n 0) (fun z hz =>
      h₀ z (hz.trans (by rw [sub_self,norm_zero]; positivity)))
    refine ⟨0,?_,by simp⟩
    simpa [point] using h1
  | stay _ ih =>
    obtain ⟨l,hl,hu⟩ := ih (by omega)
    refine ⟨l,hl,hu.trans ?_⟩
    gcongr
    omega
  | @step k p q h hpq _ ih =>
    obtain ⟨l,hl,hu⟩ := ih (by omega)
    have hd := near_dist n hpq
    have h2 := scale_arc u b x d (point n p) (point n q)
      (fun z hz => hs p (hmono h (by omega)) z (hz.trans_eq hd))
    refine ⟨_,arc_join hl h2,?_⟩
    rw [hd]
    push_cast
    linarith

end MonArc

open Filter MonArc

namespace LogPath

lemma reach_extend {w : Pt → ℝ} {i j : ℕ} {p : Pt} (h : Reach w i p) (he : i ≤ j) :
    Reach w j p := by
  induction j, he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.stay

theorem bridge_arc (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (x d : ℂ) (A : ℝ) (hz : 2*A ≤ weight f (x+d))
    (L n : ℕ) (hl : 8 ≤ L) (hn : 0 < n) (w : Pt → ℝ)
    (bound : (∀ p, Reach w (L*n) p → w p ≤ 4) →
      ∃ g : Pt → ℝ, (∀ p, g p ≠ 0 → Reach w (L*n) p) ∧
        1000*(n : ℝ)^2*Energy (L*n+1) g < ∑ p ∈ box (2*n), g p ^ 2)
    (hs : ∀ p, Reach w (L*n) p → ∀ z : ℂ, ‖z-point n p‖ ≤ (n:ℝ)⁻¹ →
      A / 4 ≤ weight f (x+d*z))
    (hu : ∀ p, Reach w (L*n) p → weight f (x+d*point n p) < 2*A → w p ≤ 4) :
    ∃ y : ℂ, ∃ l : ℝ, Arc (weight f) (A/4) x y l ∧ 2*A ≤ weight f y ∧
      l ≤ ((L:ℝ)+1) * ‖d‖ := by
  by_contra h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb (p : Pt) (hp : Reach w (L*n) p) (t : ℂ) (ht : ‖t-point n p‖ ≤ (n:ℝ)⁻¹) :
      weight f (x+d*t) < 2*A := by
    by_contra! he
    obtain ⟨l,hl',hb'⟩ := reachable_arc hs reach_extend hp le_rfl
    have hline := scale_arc (weight f) (A/4) x d (point n p) t (fun z h' => hs p hp z (h'.trans ht))
    refine h ⟨_,_,arc_join hl' hline,he,?_⟩
    have hi : ‖t-point n p‖ ≤ 1 := ht.trans (inv_le_one_of_one_le₀ hn')
    have hi' := mul_le_mul_of_nonneg_left hi (norm_nonneg d)
    rw [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0), mul_one] at hb'
    linarith
  obtain ⟨g,hg,he⟩ := bound (fun p hp => hu p hp (hb p hp _ (by simp)))
  have hR : 4*n ≤ L*n+1 := by
    have := Nat.mul_le_mul_right n hl
    omega
  refine (not_lt_of_ge (shell_estimate n (L*n+1) g hR ?_)) he
  intro r _
  let F : ℂ → ℂ := fun z => f (x+d*z)
  have hF : Differentiable ℂ F := hf.comp (by fun_prop : Differentiable ℂ (fun z => x+d*z))
  obtain ⟨p,hshell,t,ht,hle⟩ := square F hF n r hn
  refine ⟨p,hshell,?_⟩
  by_contra hne
  have h1 : 2*A ≤ weight F 1 := by simpa [weight,F] using hz
  exact (not_lt_of_ge (h1.trans hle)) (hb p (hg p hne) t ht)

end LogPath

namespace LogPath

open MonArc Filter Metric
open scoped Topology

lemma norm_in_box {L n : ℕ} (hn : 0 < n) {p : Pt} (hp : p ∈ box (L*n)) :
    ‖point n p‖ ≤ 2 * (L:ℝ) := by
  simp only [box, axis, Finset.mem_product, Finset.mem_Icc] at hp
  have hx : |(p.1:ℝ)| ≤ (L:ℝ) * n := by
    exact_mod_cast abs_le.mpr hp.1
  have hy : |(p.2:ℝ)| ≤ (L:ℝ) * n := by
    exact_mod_cast abs_le.mpr hp.2
  rw [point,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I,mul_one,Complex.norm_intCast,Complex.norm_intCast]
  linarith

theorem short (f : ℂ → ℂ) (hf : Differentiable ℂ f) : Short (weight f) := by
  obtain ⟨L,hl,hgrid⟩ := gridEstimate
  refine ⟨(L:ℝ)+1, by simp, ?_⟩
  intro x y hx hy
  let A := weight f x
  let d := y-x
  let F := fun z : ℂ => f (x+d*z)
  have hF : Differentiable ℂ F := hf.comp (by fun_prop : Differentiable ℂ (fun z => x+d*z))
  have ha : 0 < A := hx
  have h0 : weight F 0 = A := by simp [A,F,weight]
  let R : ℝ := 2*L + 2
  have hR : 0 < R := by unfold R; positivity
  let δ := 1 / (8*R^2)
  have hd : 0 < δ := by unfold δ; positivity
  have hc : Continuous (weight F) := by
    unfold weight
    exact (continuous_const.max hF.continuous.norm).log (fun z => by
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  obtain ⟨ε,he,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) R).uniformContinuousOn_of_continuous hc.continuousOn)
    (A/8) (by positivity)
  have ht : Tendsto (fun J : ℕ => (((2^J : ℕ) : ℝ))⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simp only [Nat.cast_pow,Nat.cast_ofNat,← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    · exact Eventually.of_forall (fun j => show (0:ℝ) < _ by positivity)
  obtain ⟨J,hJ,heps,hm⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((ht.eventually (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he))).and
      (ht.eventually (mesh F hF A δ R ha hd hR)))).exists
  let n : ℕ := 2^J
  have hn : 0 < n := by unfold n; positivity
  let W := fun z : ℂ => max 0 (2 * weight F z / A - 1 + δ * ‖z‖^2)
  let w := fun p : Pt => W (point n p)
  have hnn (p : Pt) : 0 ≤ w p := le_max_left _ _
  have hw : w 0 = 1 := by
    have heq : point n 0 = 0 := by simp [point]
    unfold w W
    rw [heq,h0,mul_div_cancel_right₀ _ ha.ne']
    norm_num
  have hsmall (z : ℂ) (hz : ‖z‖ ≤ R) : δ * ‖z‖^2 ≤ 1/8 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) hd.le).trans ?_
    unfold δ
    apply le_of_eq
    field_simp
  have hsg : SubGrid (L*n) w := by
    intro p hp
    by_cases hp' : 0 < w p
    · have hb : ‖point n p‖ ≤ R := (norm_in_box hn hp).trans (by unfold R; linarith)
      have e := hm (point n p) hb hp' (lt_of_le_of_lt (hsmall _ hb) (by norm_num))
      unfold w
      rw [point_e,point_w,point_n,point_s]
      exact e
    · rw [le_antisymm (not_lt.mp hp') (hnn p), mul_zero]
      exact add_nonneg (add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)
  have hr (p : Pt) (h : Reach w (L*n) p) : ‖point n p‖ ≤ (L:ℝ) := by
    have e := reachable_bound n h
    rwa [Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),mul_one] at e
  have hr' (p : Pt) (h : Reach w (L*n) p) : ‖point n p‖ ≤ R := by
    unfold R
    linarith [hr p h,Nat.cast_nonneg (α:=ℝ) L]
  have hpos (k : ℕ) (p : Pt) (h : Reach w k p) : 0 < w p := by
    induction h with
    | start => rw [hw]; norm_num
    | stay _ ih => exact ih
    | step _ _ h => exact h
  have hz : 2*A ≤ weight f (x+d) := by simpa [A,d] using hy
  refine bridge_arc f hf x d A hz L n hl hn w (hgrid J hJ w hnn hw hsg) ?_ ?_
  · intro p hp z ht'
    have hh := hpos _ p hp
    change 0 < max 0 (2 * weight F (point n p) / A - 1 + δ * ‖point n p‖^2) at hh
    have hhigh : 3/4 < 2 * weight F (point n p) / A := by
      rcases lt_max_iff.mp hh with he' | he'
      · exact (lt_irrefl _ he').elim
      · linarith [hsmall _ (hr' p hp)]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hb : z ∈ closedBall (0:ℂ) R := by
      rw [mem_closedBall,dist_zero_right]
      have ht'' := norm_le_norm_sub_add z (point n p)
      unfold R
      linarith [inv_le_one_of_one_le₀ hn',hr p hp,Nat.cast_nonneg (α:=ℝ) L]
    have hbp : point n p ∈ closedBall (0:ℂ) R := by
      rw [mem_closedBall,dist_zero_right]
      exact hr' p hp
    have hdiff := hu z hb (point n p) hbp (by rw [dist_eq_norm]; exact lt_of_le_of_lt ht' heps)
    rw [Real.dist_eq] at hdiff
    change A / 4 ≤ weight F z
    linarith [(abs_lt.mp hdiff).1, (lt_div_iff₀ ha).mp hhigh]
  · intro p hp hlow
    change weight F (point n p) < 2*A at hlow
    apply max_le (by norm_num)
    have hb : 2 * weight F (point n p) / A < 4 := (div_lt_iff₀ ha).mpr (by linarith)
    linarith [hsmall _ (hr' p hp)]

end LogPath

/- The high-derivative argument for growth is from ElonSG's issue 3 comment
https://github.com/lean4human/L4H-20261216-130728-8D82-EntireFunctionHasOnePathForAllInversePowerIntegrals/issues/3#issuecomment-7791420804
(checked 2026-12-21). The polynomial is obtained by truncating the entire
Taylor series in case its coefficients eventually vanish. -/

open Filter

namespace LogPath

theorem high_derivative (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, f z = p.eval z) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ iteratedDeriv n f 0 ≠ 0 := by
  by_contra! h
  apply hn
  let a := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  refine ⟨∑ n ∈ Finset.range m, Polynomial.C (a n) * Polynomial.X ^ n, ?_⟩
  intro z
  have htz : (∑' n : ℕ, a n * z ^ n) = f z := by
    simpa only [a, sub_zero] using Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf
  rw [← htz, tsum_eq_sum (s:=Finset.range m)]
  · simp [Polynomial.eval_finsetSum]
  · intro n hn'
    have hm : m ≤ n := Nat.le_of_not_gt (mt Finset.mem_range.mpr hn')
    simp [a,h n hm]

theorem growth (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, f z = p.eval z) : Growth (weight f) := by
  intro a _
  obtain ⟨m,hm⟩ := exists_nat_gt a
  obtain ⟨n,hmn,hD⟩ := high_derivative f hf hn (m+1)
  have hd : 0 < ‖iteratedDeriv n f 0‖ := norm_pos_iff.mpr hD
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_gt_atTop ((n.factorial : ℝ) / ‖iteratedDeriv n f 0‖)] with R hR hlarge
  have hr : 0 < R := one_pos.trans hR
  by_contra! h
  have hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ R ^ m := by
    intro z hz
    have he : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    have hlog := (h z he).trans_le
      (mul_le_mul_of_nonneg_right hm.le (Real.log_nonneg hR.le))
    rw [weight, ← Real.log_pow] at hlog
    exact (le_max_right 1 _).trans
      ((Real.log_lt_log_iff (zero_lt_one.trans_le (le_max_left _ _)) (pow_pos hr m)).mp hlog).le
  have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n hr hf.diffContOnCl hb
  have hi := (le_div_iff₀ (pow_pos hr n)).mp hest
  have hl := (div_lt_iff₀ hd).mp hlarge
  have hp : R^(m+1) ≤ R^n := pow_le_pow_right₀ hR.le hmn
  have hfinal := (mul_le_mul_of_nonneg_left hp hd.le).trans hi
  rw [pow_succ] at hfinal
  linarith [mul_lt_mul_of_pos_right hl (pow_pos hr m)]



end LogPath
