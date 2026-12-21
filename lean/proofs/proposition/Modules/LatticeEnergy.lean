import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.GCongr

namespace MonArc

abbrev Pt := ℤ × ℤ

def axis (r : ℕ) := Finset.Icc (-(r : ℤ)) (r : ℤ)
def box (r : ℕ) : Finset Pt := axis r ×ˢ axis r

def east (p : Pt) : Pt := (p.1 + 1, p.2)
def west (p : Pt) : Pt := (p.1 - 1, p.2)
def north (p : Pt) : Pt := (p.1, p.2 + 1)
def south (p : Pt) : Pt := (p.1, p.2 - 1)

def Near (p q : Pt) : Prop := q = east p ∨ q = west p ∨ q = north p ∨ q = south p

inductive Reach (w : Pt → ℝ) : ℕ → Pt → Prop
  | start : Reach w 0 0
  | stay {n p} : Reach w n p → Reach w (n+1) p
  | step {n p q} : Reach w n p → Near p q → 0 < w q → Reach w (n+1) q

def Energy (R : ℕ) (g : Pt → ℝ) : ℝ :=
  ∑ p ∈ box R, ((g p - g (east p))^2 + (g p - g (north p))^2)

def SubGrid (R : ℕ) (w : Pt → ℝ) : Prop :=
  ∀ p ∈ box R, 4*w p ≤ w (east p) + w (west p) + w (north p) + w (south p)

def GridEstimate : Prop :=
  ∃ L : ℕ, 8 ≤ L ∧ ∀ J : ℕ, 2 ≤ J →
    let N := 2^J
    ∀ w : Pt → ℝ, (∀ p, 0 ≤ w p) → w 0 = 1 → SubGrid (L*N) w →
      (∀ p, Reach w (L*N) p → w p ≤ 4) →
      ∃ g : Pt → ℝ, (∀ p, g p ≠ 0 → Reach w (L*N) p) ∧
        1000*(N : ℝ)^2*Energy (L*N+1) g < ∑ p ∈ box (2*N), g p ^ 2

end MonArc

namespace MonArc.Grid
open Finset

variable {R n t : ℕ} {p q : Pt} {w : Pt → ℝ}

theorem inBox : p ∈ box n ↔
    (-(n : ℤ) ≤ p.1 ∧ p.1 ≤ n) ∧ (-(n : ℤ) ≤ p.2 ∧ p.2 ≤ n) := by
  simp [box, axis]

theorem box_mono (h : n ≤ t) : box n ⊆ box t := by
  intro x hx
  rw [inBox] at hx ⊢
  omega

theorem near_rev (h : Near p q) : Near q p := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (by simp [west,east]))
  · exact Or.inl (by simp [west,east])
  · exact Or.inr (Or.inr (Or.inr (by simp [north,south])))
  · exact Or.inr (Or.inr (Or.inl (by simp [north,south])))

theorem near_box (h : p ∈ box n) (e : Near p q) : q ∈ box (n+1) := by
  rw [inBox] at h ⊢
  rcases e with rfl | rfl | rfl | rfl <;> simp only [east,west,north,south] <;> omega

theorem reach_box (h : Reach w n p) : p ∈ box n := by
  induction h with
  | start => simp [inBox]
  | stay _ ih => exact box_mono (Nat.le_succ _) ih
  | step _ h _ ih => exact near_box ih h

theorem reach_mono (hn : n ≤ t) (h : Reach w n p) : Reach w t p := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.stay

theorem ee (p : Pt) : Near p (east p) := Or.inl rfl
theorem nn (p : Pt) : Near p (north p) := Or.inr (Or.inr (Or.inl rfl))
theorem we (p : Pt) : west (east p) = p := by simp [east,west]
theorem sn (p : Pt) : south (north p) = p := by simp [north,south]

def Lives (n : ℕ) (f : Pt → ℝ) := ∀ p, f p ≠ 0 → p ∈ box n

theorem shift_sum {f : Pt → ℝ} (hf : Lives R f)
    (a b : Pt → Pt) (hinv : ∀ p, b (a p) = p) (hrev : ∀ p, a (b p) = p)
    (ha : ∀ p, Near p (a p)) :
    (∑ p ∈ box (R+1), f (a p)) = ∑ p ∈ box (R+1), f p := by
  classical
  have filt (g : Pt → ℝ) : (∑ p ∈ box (R+1), g p) =
      ∑ p ∈ (box (R+1)).filter (fun p => g p ≠ 0), g p :=
    (sum_filter_of_ne (fun _ _ h => h)).symm
  rw [filt (fun p => f (a p)), filt f]
  apply sum_bij (fun p _ => a p)
  · intro p hp
    obtain ⟨_,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨box_mono (Nat.le_succ _) (hf _ h),h⟩
  · intro p _ q _ he
    exact (hinv p).symm.trans ((congrArg b he).trans (hinv q))
  · intro q hq
    obtain ⟨_,h⟩ := mem_filter.mp hq
    have hb : Near q (b q) := by simpa [hrev] using near_rev (ha (b q))
    exact ⟨b q,mem_filter.mpr ⟨near_box (hf _ h) hb,by rwa [hrev]⟩, hrev q⟩
  · intros; rfl

theorem sum_east {f : Pt → ℝ} (hf : Lives R f) :
    (∑ p ∈ box (R+1), f (east p)) = ∑ p ∈ box (R+1), f p :=
  shift_sum hf east west we (fun p => by simp [east,west]) ee

theorem sum_north {f : Pt → ℝ} (hf : Lives R f) :
    (∑ p ∈ box (R+1), f (north p)) = ∑ p ∈ box (R+1), f p :=
  shift_sum hf north south sn (fun p => by simp [north,south]) nn

def work (R : ℕ) (v c : Pt → ℝ) :=
  ∑ p ∈ box (R+1), (v p * v (east p) * (c p - c (east p))^2 +
    v p * v (north p) * (c p - c (north p))^2)

theorem cacci {v c : Pt → ℝ} (hv : ∀ p, 0 ≤ v p) (hs : SubGrid R v) (hc : Lives R c) :
    Energy (R+1) (fun p => c p*v p) ≤ work R v c := by
  let F (a : Pt → Pt) (p : Pt) := c p ^ 2 * v p * (v (a p) - v p)
  have hF (a : Pt → Pt) : Lives R (F a) := by
    intro p hp
    apply hc
    intro h
    exact hp (by simp [F,h])
  have H : 0 ≤ ∑ p ∈ box (R+1), ((F east p + F west p) + (F north p + F south p)) := by
    apply sum_nonneg
    intro p _
    by_cases h : c p = 0
    · simp [F,h]
    have h1 := hs p (hc p h)
    have h2 := mul_nonneg (mul_nonneg (sq_nonneg (c p)) (hv p)) (sub_nonneg.mpr h1)
    simp only [F]
    linarith only [h2]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_east (hF west),
    ← sum_north (hF south),← sum_add_distrib,← sum_add_distrib,← sum_add_distrib] at H
  apply sub_nonneg.mp
  unfold work Energy
  rw [← sum_sub_distrib]
  refine H.trans_eq (sum_congr rfl ?_)
  intro p _
  simp only [F,we,sn]
  ring

theorem sub_sq (hs : SubGrid R w) (hw : ∀ p, 0 ≤ w p) :
    SubGrid R (fun p => w p ^ 2) := by
  intro p hp
  have h := mul_le_mul_of_nonneg_left (hs p hp) (hw p)
  linarith only [h, sq_nonneg (w p - w (east p)), sq_nonneg (w p - w (west p)),
    sq_nonneg (w p - w (north p)), sq_nonneg (w p - w (south p))]

theorem sub_pow (hs : SubGrid R w) (hw : ∀ p, 0 ≤ w p) (j : ℕ) :
    SubGrid R (fun p => w p ^ (2^j)) := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    simpa only [pow_succ, pow_mul] using sub_sq ih (fun p => pow_nonneg (hw p) _)

end MonArc.Grid

namespace MonArc.Grid
open Finset
variable {R : ℕ} {g : Pt → ℝ}

def delta (g : Pt → ℝ) (a : Pt → Pt) (p : Pt) := |g p ^2 - g (a p)^2|

theorem line_bound (f : ℤ → ℝ) (a b x : ℤ) (ha : f a = 0) (hl : a ≤ x) (hr : x ≤ b) :
    f x ≤ ∑ i ∈ Icc a b, |f i - f (i+1)| := by
  have aux (n : ℕ) : f (a+n) ≤ ∑ i ∈ Ico a (a+n), |f i - f (i+1)| := by
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      have eq : Ico a (a+n+1) = insert (a+n) (Ico a (a+n)) := by
        ext; simp only [mem_Ico,mem_insert]; omega
      rw [Nat.cast_succ, ← add_assoc, eq,
        sum_insert (by simp)]
      linarith only [ih, neg_le_abs (f (a+n) - f (a+n+1))]
  have hx : a + ((x-a).toNat : ℤ) = x := by omega
  have h := aux (x-a).toNat
  rw [hx] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_Icc.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.le.trans hr⟩)
    (fun _ _ _ => abs_nonneg _))

theorem delta_sq (hg : Lives R g) (a : Pt → Pt)
    (hh : ∀ {f : Pt → ℝ}, Lives R f →
      (∑ p ∈ box (R+1), f (a p)) = ∑ p ∈ box (R+1), f p)
    (hE : (∑ p ∈ box (R+1), (g p - g (a p))^2) ≤ Energy (R+1) g) :
    (∑ p ∈ box (R+1), delta g a p)^2 ≤
    4 * (∑ p ∈ box (R+1), g p^2) * Energy (R+1) g := by
  have H := sum_mul_sq_le_sq_mul_sq (box (R+1))
    (fun p => |g p + g (a p)|) (fun p => |g p - g (a p)|)
  have h (p : Pt) : |g p + g (a p)| * |g p - g (a p)| = delta g a p := by
    rw [← abs_mul,← sq_sub_sq]
    rfl
  simp only [h,sq_abs] at H
  refine H.trans (mul_le_mul ?_ hE (sum_nonneg fun _ _ => sq_nonneg _)
    (by exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)))
  have hv : Lives R (fun p => g p^2) := by
    intro p hp
    exact hg p (fun h => hp (by simp [h]))
  calc
    _ ≤ ∑ p ∈ box (R+1), (2 * (g p ^ 2 + g (a p) ^ 2)) := by
      apply sum_le_sum
      intro p _
      linarith only [sq_nonneg (g p - g (a p))]
    _ = _ := by rw [← mul_sum,sum_add_distrib,hh hv]; ring

theorem sobolev (hg : Lives R g) :
    (∑ p ∈ box (R+1), g p^4) ≤
    4 * (∑ p ∈ box (R+1), g p^2) * Energy (R+1) g := by
  let I := axis (R+1)
  let H (y : ℤ) := ∑ x ∈ I, delta g east (x,y)
  let V (x : ℤ) := ∑ y ∈ I, delta g north (x,y)
  have row (x y : ℤ) (hx : x ∈ I) : g (x,y)^2 ≤ H y := by
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
    apply line_bound (fun t => g (t,y)^2) _ _ x _ hx₁ hx₂
    have hz : g (-((↑(R+1) : ℤ)),y) = 0 := by
      by_contra h
      have h' := (inBox.mp (hg _ h)).1.1
      simp at h'
    rw [hz]; norm_num
  have col (x y : ℤ) (hy : y ∈ I) : g (x,y)^2 ≤ V x := by
    obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp hy
    apply line_bound (fun t => g (x,t)^2) _ _ y _ hy₁ hy₂
    have hz : g (x,-((↑(R+1) : ℤ))) = 0 := by
      by_contra h
      have h' := (inBox.mp (hg _ h)).2.1
      simp at h'
    rw [hz]; norm_num
  have leH := delta_sq hg east sum_east (by
    apply sum_le_sum; intro p _; exact le_add_of_nonneg_right (sq_nonneg _))
  have leV := delta_sq hg north sum_north (by
    apply sum_le_sum; intro p _; exact le_add_of_nonneg_left (sq_nonneg _))
  calc
    _ ≤ ∑ p ∈ box (R+1), V p.1 * H p.2 := by
      apply sum_le_sum
      rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      rw [show g (x,y)^4 = g (x,y)^2*g (x,y)^2 by ring]
      exact mul_le_mul (col x y hy) (row x y hx) (sq_nonneg _) ((sq_nonneg _).trans (col _ _ hy))
    _ = (∑ p ∈ box (R+1), delta g north p) * (∑ p ∈ box (R+1), delta g east p) := by
      simp only [box,sum_product]
      rw [sum_comm (f := fun x y => delta g east (x,y))]
      change (∑ x ∈ I, ∑ y ∈ I, V x * H y) = (∑ x ∈ I, V x) * ∑ y ∈ I, H y
      simp only [sum_mul,mul_sum]
      exact sum_comm
    _ ≤ _ := by
      linarith only [leH, leV, sq_nonneg ((∑ p ∈ box (R+1), delta g north p) -
        (∑ p ∈ box (R+1), delta g east p))]

end MonArc.Grid

namespace MonArc.Grid
open Finset
noncomputable section
open scoped Classical

variable {R a b n : ℕ} {w v : Pt → ℝ} {p q : Pt}

def depth (w : Pt → ℝ) (R : ℕ) (p : Pt) :=
  Nat.find (show ∃ n, Reach w n p ∨ R < n from ⟨R+1,Or.inr (Nat.lt_succ_self R)⟩)

theorem depth_le (h : Reach w n p) : depth w R p ≤ n :=
  Nat.find_min' _ (Or.inl h)

theorem depth_spec (h : depth w R p ≤ R) : Reach w (depth w R p) p := by
  have hs : Reach w (depth w R p) p ∨ R < depth w R p :=
    Nat.find_spec (show ∃ n, Reach w n p ∨ R < n from ⟨R+1,Or.inr (Nat.lt_succ_self R)⟩)
  exact hs.resolve_right (not_lt.mpr h)

theorem depth_step (e : Near p q) (hq : 0 < w q) :
    depth w R q ≤ depth w R p + 1 := by
  by_cases hp : depth w R p ≤ R
  · exact depth_le ((depth_spec hp).step e hq)
  · exact Nat.find_min' _ (Or.inr (by omega))

def amp (a b t : ℕ) := min b (a+b-t)
def cut (w : Pt → ℝ) (R a b : ℕ) (p : Pt) : ℝ :=
  (amp a b (depth w R p) : ℝ) / b

theorem cut_one (hb : 0 < b) (h : depth w R p ≤ a) : cut w R a b p = 1 := by
  have h1 : amp a b (depth w R p) = b := by unfold amp; omega
  rw [cut,h1,div_self (by positivity)]

theorem cut_zero (h : a+b ≤ depth w R p) : cut w R a b p = 0 := by
  have h1 : amp a b (depth w R p) = 0 := by unfold amp; omega
  rw [cut,h1,Nat.cast_zero,zero_div]

theorem cut_le (hb : 0 < b) : 0 ≤ cut w R a b p ∧ cut w R a b p ≤ 1 := by
  unfold cut
  refine ⟨by positivity, (div_le_iff₀ (by positivity : (0 : ℝ) < b)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (min_le_left b (a+b-depth w R p))

theorem cut_lives (h : a+b ≤ R) : Lives R (cut w R a b) := by
  intro x hx
  have hs : depth w R x < a+b := lt_of_not_ge fun hl => hx (cut_zero hl)
  exact box_mono (hs.le.trans h) (reach_box (depth_spec (hs.le.trans h)))

theorem cut_diff (hb : 0 < b) (e : Near p q) (hp : 0 < w p) (hq : 0 < w q) :
    (cut w R a b p - cut w R a b q)^2 ≤ 1 / (b : ℝ)^2 := by
  have h1 := depth_step (R := R) e hq
  have h2 := depth_step (R := R) (near_rev e) hp
  have H1 : (amp a b (depth w R p) : ℝ) ≤ (amp a b (depth w R q) : ℝ) + 1 := by
    exact_mod_cast (show amp a b (depth w R p) ≤ amp a b (depth w R q) + 1 by unfold amp; omega)
  have H2 : (amp a b (depth w R q) : ℝ) ≤ (amp a b (depth w R p) : ℝ) + 1 := by
    exact_mod_cast (show amp a b (depth w R q) ≤ amp a b (depth w R p) + 1 by unfold amp; omega)
  unfold cut
  rw [← sub_div,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have H := mul_nonneg (sub_nonneg.mpr H1) (sub_nonneg.mpr H2)
  linarith only [H]

def massAt (R n : ℕ) (w v : Pt → ℝ) (p : Pt) :=
  if depth w R p ≤ n then (v p)^2 else 0

def mass (R n : ℕ) (w v : Pt → ℝ) :=
  ∑ p ∈ box (R+1), massAt R n w v p

theorem mass_nn (R n : ℕ) (w v : Pt → ℝ) (p : Pt) : 0 ≤ massAt R n w v p := by
  unfold massAt
  split <;> positivity

theorem mass_lives (hn : n ≤ R) : Lives R (massAt R n w v) := by
  intro p hp
  have h : depth w R p ≤ n := by
    by_contra h
    simp [massAt,h] at hp
  exact box_mono (h.trans hn) (reach_box (depth_spec (h.trans hn)))

theorem edge_work (hb : 0 < b) (e : Near p q)
    (hv : ∀ p, 0 ≤ v p) (hp : ∀ p, 0 < v p → 0 < w p) :
    v p * v q * (cut w R a b p - cut w R a b q)^2 ≤
      (massAt R (a+b) w v p + massAt R (a+b) w v q) / (b : ℝ)^2 := by
  have H := div_nonneg (add_nonneg (mass_nn R (a+b) w v p)
    (mass_nn R (a+b) w v q)) (sq_nonneg (b : ℝ))
  by_cases h : v p = 0
  · simpa [h] using H
  by_cases h' : v q = 0
  · simpa [h'] using H
  have vp := hp p (lt_of_le_of_ne (hv p) (Ne.symm h))
  have vq := hp q (lt_of_le_of_ne (hv q) (Ne.symm h'))
  by_cases he : cut w R a b p = cut w R a b q
  · simpa [he] using H
  have H1 := depth_step (R := R) e vq
  have H2 := depth_step (R := R) (near_rev e) vp
  have H3 : depth w R p < a+b ∨ depth w R q < a+b := by
    by_contra hbad
    have hl := le_of_not_gt (fun hl => hbad (Or.inl hl))
    have hr := le_of_not_gt (fun hr => hbad (Or.inr hr))
    exact he ((cut_zero hl).trans (cut_zero hr).symm)
  have hm : depth w R p ≤ a+b := by omega
  have hn : depth w R q ≤ a+b := by omega
  simp only [massAt, ite_eq_left hm, ite_eq_left hn]
  refine (mul_le_mul_of_nonneg_left (cut_diff hb e vp vq) (mul_nonneg (hv p) (hv q))).trans ?_
  rw [← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [sq_nonneg (v p - v q),sq_nonneg (v p),sq_nonneg (v q)]

theorem cut_work (hb : 0 < b) (h : a+b ≤ R)
    (hv : ∀ p, 0 ≤ v p) (hp : ∀ p, 0 < v p → 0 < w p) :
    work R v (cut w R a b) ≤ 4 * mass R (a+b) w v / (b : ℝ)^2 := by
  let M := massAt R (a+b) w v
  have hM : Lives R M := mass_lives h
  calc
    _ ≤ ∑ p ∈ box (R+1), ((M p + M (east p)) / (b : ℝ)^2 +
        (M p + M (north p)) / (b : ℝ)^2) :=
      sum_le_sum fun p _ => add_le_add (edge_work hb (ee p) hv hp) (edge_work hb (nn p) hv hp)
    _ = _ := by
      simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul, sum_east hM, sum_north hM]
      change _ = 4 * (∑ p ∈ box (R+1), M p) * ((b : ℝ)^2)⁻¹
      ring

end
end MonArc.Grid

namespace MonArc.Grid
open Finset
noncomputable section

variable {R a b : ℕ} {w v : Pt → ℝ}

theorem mass_pos (R n : ℕ) (w v : Pt → ℝ) : 0 ≤ mass R n w v :=
  sum_nonneg fun p _ => mass_nn _ _ _ _ p

theorem moser_step (hb : 0 < b) (h : a+b ≤ R)
    (hv : ∀ p, 0 ≤ v p) (hp : ∀ p, 0 < v p → 0 < w p) (hs : SubGrid R v) :
    mass R a w (fun p => v p ^2) ≤ 16 * (mass R (a+b) w v)^2 / (b : ℝ)^2 := by
  let c := cut w R a b
  let f (p : Pt) := c p * v p
  have hc : Lives R c := cut_lives h
  have hf : Lives R f := fun p hx => hc _ (fun hz => hx (by simp [f,hz]))
  have hE := (cacci hv hs hc).trans (cut_work hb h hv hp)
  have hz : 0 ≤ Energy (R+1) f := by
    exact sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hM : (∑ p ∈ box (R+1), f p ^2) ≤ mass R (a+b) w v := by
    apply sum_le_sum
    intro p _
    unfold massAt
    split
    · have hu : 0 ≤ c p ∧ c p ≤ 1 := cut_le hb
      exact pow_le_pow_left₀ (mul_nonneg hu.1 (hv p)) (mul_le_of_le_one_left (hv p) hu.2) _
    · rename_i h'
      have h0 : c p = 0 := cut_zero (le_of_not_ge h')
      simp [f,h0]
  calc
    _ ≤ ∑ p ∈ box (R+1), f p ^4 := by
      apply sum_le_sum
      intro p _
      unfold massAt
      split
      · rename_i h'
        have h1 : c p = 1 := cut_one hb h'
        unfold f
        rw [h1]
        exact le_of_eq (by ring)
      · exact pow_nonneg (mul_nonneg (cut_le hb).1 (hv p)) _
    _ ≤ _ := sobolev hf
    _ ≤ 4 * mass R (a+b) w v * (4 * mass R (a+b) w v / (b : ℝ)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hE hz
        (mul_nonneg (by norm_num) (mass_pos _ _ _ _))
    _ = _ := by ring

theorem step_arith {x y t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hy : t^2 ≤ 256 * y)
    (hu : y ≤ 16 * x^2 / t^2) : (2*t)^2 ≤ 256 * x := by
  have hsq : t^2 * t^2 ≤ 4096 * x^2 := by
    have hh := mul_le_mul_of_nonneg_right hy (sq_nonneg t)
    have hu' := (le_div_iff₀ (by positivity : 0 < t^2)).mp hu
    linarith only [hh,hu']
  by_contra! h
  have hn := mul_pos (sub_pos.mpr h) (show 0 < (2*t)^2 + 256*x by positivity)
  linarith only [hn,hsq]

-- At each induction step we halve the radius and square the weight.
theorem moser (j : ℕ) (hR : 2^j ≤ R) (hv : ∀ p, 0 ≤ v p)
    (hp : ∀ p, 0 < v p → 0 < w p) (hs : SubGrid R v) (h0 : v 0 = 1) :
    ((2^j : ℕ) : ℝ)^2 ≤ 256 * mass R (2^j) w v := by
  induction j generalizing v with
  | zero =>
    have h := single_le_sum (f := massAt R (2^0) w v)
      (fun p _ => mass_nn _ _ _ _ p) (show (0 : Pt) ∈ box (R+1) by simp [inBox]; omega)
    have hd : depth w R 0 ≤ 2^0 := (depth_le Reach.start).trans (Nat.zero_le _)
    have hm : 1 ≤ mass R (2^0) w v := by
      apply le_trans _ h
      rw [massAt,ite_eq_left hd,h0]
      norm_num
    norm_num at hm ⊢
    linarith
  | succ j ih =>
    have h : 2^j+2^j ≤ R := by rw [pow_succ] at hR; omega
    have hh := ih (v := fun p => v p ^2) (by omega) (fun _ => sq_nonneg _)
      (fun p hx => hp p (lt_of_le_of_ne (hv p) (by
        intro he
        simp [← he] at hx)))
      (sub_sq hs hv) (by simp [h0])
    have hstep := moser_step (a := 2^j) (b := 2^j) (by positivity) h hv hp hs
    rw [pow_succ (2 : ℕ) j, Nat.mul_two, Nat.cast_add, ← two_mul]
    exact step_arith (mass_pos _ _ _ _) (by positivity) hh hstep

end
end MonArc.Grid

namespace MonArc.Grid
open Finset
noncomputable section

variable {R a N n : ℕ} {p q : Pt} {w c : Pt → ℝ}

theorem box_size (n : ℕ) : (box n).card = (2*n+1)^2 := by
  have hi : (axis n).card = 2*n+1 := by
    rw [axis,Int.card_Icc]
    omega
  rw [box, card_product, hi, sq]

theorem restrict_mass (h : n ≤ R) :
    mass R n w w = ∑ p ∈ box n, massAt R n w w p := by
  symm
  apply sum_subset (box_mono (h.trans (Nat.le_succ _)))
  intro p _ hp
  by_contra hbad
  have hh : depth w R p ≤ n := by
    by_contra h'
    simp [massAt,h'] at hbad
  exact hp (box_mono hh (reach_box (depth_spec (hh.trans h))))

theorem global_bound (ha : 0 < a) (hr : a+a ≤ R)
    (hw : ∀ p, 0 ≤ w p) (ht : ∀ p, Reach w R p → w p ≤ 4) :
    work R w (cut w R a a) ≤ 1600 := by
  have hm : mass R (a+a) w w ≤ ∑ _p ∈ box (a+a), (16 : ℝ) := by
    rw [restrict_mass hr]
    apply sum_le_sum
    intro p _
    unfold massAt
    split
    · rename_i h
      have H := ht p (reach_mono (h.trans hr) (depth_spec (h.trans hr)))
      exact (pow_le_pow_left₀ (hw p) H 2).trans (by norm_num)
    · norm_num
  rw [sum_const,nsmul_eq_mul,box_size] at hm
  push_cast at hm
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb : (2*((a : ℝ)+a)+1)^2 ≤ (5*(a : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (cut_work ha hr hw (fun _ h => h)).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (a : ℝ)^2)]
  linarith only [hm,hb]

theorem split_edge (ha : 0 < a) (hw : ∀ p, 0 ≤ w p)
    (hc : ∀ p, a ≤ depth w R p → c p = 0) (e : Near p q) :
    w p * w q * (c p + cut w R a a p - (c q + cut w R a a q))^2 =
    w p * w q * (c p - c q)^2 + w p * w q * (cut w R a a p - cut w R a a q)^2 := by
  by_cases h1 : w p = 0
  · simp [h1]
  by_cases h2 : w q = 0
  · simp [h2]
  have H1 := depth_step (R := R) e (lt_of_le_of_ne (hw q) (Ne.symm h2))
  have H2 := depth_step (R := R) (near_rev e) (lt_of_le_of_ne (hw p) (Ne.symm h1))
  by_cases h : a ≤ depth w R p ∧ a ≤ depth w R q
  · rw [hc _ h.1,hc _ h.2]
    ring
  · rw [cut_one ha (show depth w R p ≤ a by omega),cut_one ha (show depth w R q ≤ a by omega)]
    ring

theorem multi (R N : ℕ) (hN : 0 < N) (hw : ∀ p, 0 ≤ w p)
    (ht : ∀ p, Reach w R p → w p ≤ 4) (t : ℕ) (hr : 2^t*N ≤ R) :
    ∃ c : Pt → ℝ, (∀ p, depth w R p ≤ N → c p = t) ∧
      (∀ p, 2^t*N ≤ depth w R p → c p = 0) ∧ work R w c ≤ 1600 * t := by
  induction t with
  | zero =>
    refine ⟨fun _ => 0,fun _ _ => by simp,fun _ _ => rfl,?_⟩
    simp [work]
  | succ t ih =>
    let a := 2^t*N
    have ha : 0 < a := by unfold a; positivity
    have he : 2^(t+1)*N = a+a := by unfold a; ring
    rw [he] at hr
    obtain ⟨c,h1,h0,hc⟩ := ih (show a ≤ R by omega)
    have hN' : N ≤ a := Nat.le_mul_of_pos_left N (by positivity)
    refine ⟨fun p => c p + cut w R a a p,?_,?_,?_⟩
    · intro p hp
      dsimp only
      rw [h1 p hp,cut_one ha (hp.trans hN'), Nat.cast_succ]
    · intro p hp
      dsimp only
      rw [he] at hp
      rw [h0 p (show a ≤ depth w R p by omega),cut_zero hp,add_zero]
    · have H : work R w (fun p => c p + cut w R a a p) =
          work R w c + work R w (cut w R a a) := by
        unfold work
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro p _
        rw [split_edge ha hw h0 (ee p),split_edge ha hw h0 (nn p)]
        ring
      rw [H,Nat.cast_succ]
      linarith only [hc,global_bound ha hr hw ht]

theorem large_mass (h : N ≤ R) (t : ℕ) (h1 : ∀ p, depth w R p ≤ N → c p = t) :
    (t : ℝ)^2 * mass R N w w ≤ ∑ p ∈ box (2*N), (c p * w p)^2 := by
  rw [restrict_mass h, mul_sum]
  refine (sum_le_sum (g := fun p => (c p * w p)^2) ?_).trans ?_
  · intro p _
    unfold massAt
    split
    · rename_i h'
      rw [h1 p h',mul_pow]
    · rw [mul_zero]
      exact sq_nonneg _
  · exact sum_le_sum_of_subset_of_nonneg (box_mono (by omega)) (fun _ _ _ => sq_nonneg _)

theorem finish {m t n E S : ℝ} (ht : 409600000 < t) (hn : 0 < n)
    (he : E ≤ 1600 * t) (hm : n^2 ≤ 256 * m) (hs : t^2 * m ≤ S) :
    1000 * n^2 * E < S := by
  have ht' : 0 < t := by linarith
  have h1 := mul_le_mul_of_nonneg_left he (sq_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
  have h3 := mul_pos (sub_pos.mpr ht) (show 0 < t * n^2 by positivity)
  linarith only [h1,h2,h3,hs]

theorem enough (t : ℕ) (ht : 409600000 < (t : ℝ)) (hL : 8 ≤ 2^t) :
    GridEstimate := by
  refine ⟨2^t,hL,?_⟩
  intro J _ n w hw h0 hs hb
  have hn : 0 < n := by unfold n; positivity
  have hR : n ≤ 2^t*n := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨c,h1,hc,hE⟩ := multi _ n hn hw hb t le_rfl
  have hl : Lives (2^t*n) c := by
    intro p hp
    have h : depth w (2^t*n) p ≤ 2^t*n :=
      le_of_not_gt (fun h => hp (hc p h.le))
    exact box_mono h (reach_box (depth_spec h))
  refine ⟨fun p => c p * w p,?_,?_⟩
  · intro p hp
    dsimp only at hp
    have h : depth w (2^t*n) p ≤ 2^t*n :=
      le_of_not_gt (fun h => hp (by rw [hc p h.le,zero_mul]))
    exact reach_mono h (depth_spec h)
  · exact finish ht (by positivity) ((cacci hw hs hl).trans hE)
      (moser J hR hw (fun _ hx => hx) hs h0) (large_mass hR t h1)

end
end MonArc.Grid

namespace MonArc

theorem gridEstimate : GridEstimate := by
  obtain ⟨t,ht,h3⟩ : ∃ t : ℕ, 409600000 < (t : ℝ) ∧ 3 ≤ t :=
    ⟨409600001, by norm_num, by decide⟩
  have hL := (show 8 ≤ (2 : ℕ)^3 by norm_num).trans (Nat.pow_le_pow_right (by decide) h3)
  exact Grid.enough t ht hL


end MonArc

namespace MonArc

open Finset

def shell (n r : ℕ) (p : Pt) : Prop :=
  - (r : ℤ) ≤ p.1 - n ∧ p.1 - n ≤ r ∧ - (r : ℤ) ≤ p.2 ∧ p.2 ≤ r ∧
    (p.1 - n = - (r : ℤ) ∨ p.1 - n = r ∨ p.2 = - (r : ℤ) ∨ p.2 = r)

def corner (n r i : ℕ) : Pt :=
  if i < 2*r then ((n : ℤ) - r + i, -(r : ℤ))
  else if i < 4*r then ((n : ℤ) + r, (i : ℤ) - 3*r)
  else if i < 6*r then ((n : ℤ) + 5*r - i, (r : ℤ))
  else ((n : ℤ) - r, 7*(r : ℤ) - i)

def edgeBase (n r i : ℕ) : Pt × Bool :=
  if i < 2*r then (corner n r i, true)
  else if i < 4*r then (corner n r i, false)
  else if i < 6*r then (corner n r (i+1), true)
  else (corner n r (i+1), false)

lemma corner_shell {n r i : ℕ} (hi : i ≤ 8*r) : shell n r (corner n r i) := by
  unfold corner
  split_ifs <;> simp [shell] <;> omega

lemma edge_shell {n r i : ℕ} (hi : i < 8*r) : shell n r (edgeBase n r i).1 := by
  unfold edgeBase
  split_ifs
  · exact corner_shell hi.le
  · exact corner_shell hi.le
  · exact corner_shell (i := i+1) hi
  · exact corner_shell (i := i+1) hi

lemma unique_shell {n r s : ℕ} {p : Pt} (h : shell n r p) (k : shell n s p) :
    r = s := by
  unfold shell at *
  omega

lemma on_corner {n r : ℕ} (hr : 0 < r) {p : Pt} (h : shell n r p) :
    ∃ i ∈ range (8*r), corner n r i = p := by
  rcases p with ⟨x,y⟩
  simp only [shell] at h
  by_cases h₁ : y = -(r : ℤ) ∧ x - n < r
  · refine ⟨(x - n + r).toNat, mem_range.mpr (by omega), ?_⟩
    unfold corner
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  by_cases h₂ : x - n = r ∧ y < r
  · refine ⟨(y + 3*r).toNat, mem_range.mpr (by omega), ?_⟩
    unfold corner
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  by_cases h₃ : y = r ∧ -(r : ℤ) < x - n
  · refine ⟨((n : ℤ) + 5*r - x).toNat, mem_range.mpr (by omega), ?_⟩
    unfold corner
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  refine ⟨(7*(r : ℤ) - y).toNat, mem_range.mpr (by omega), ?_⟩
  unfold corner
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

lemma edge_formula {n r i : ℕ} (_hi : i < 8*r) :
    edgeBase n r i =
    if i < 2*r then (((n : ℤ) - r + i, -(r : ℤ)), true)
    else if i < 4*r then (((n : ℤ) + r, (i : ℤ) - 3*r), false)
    else if i < 6*r then (((n : ℤ) + 5*r - i - 1, (r : ℤ)), true)
    else (((n : ℤ) - r, 7*(r : ℤ) - i - 1), false) := by
  unfold edgeBase corner
  split_ifs <;> simp <;> omega

lemma edge_inj {n r i j : ℕ} (hi : i < 8*r) (hj : j < 8*r)
    (e : edgeBase n r i = edgeBase n r j) : i = j := by
  rw [edge_formula hi, edge_formula hj] at e
  split_ifs at e <;> simp [Prod.mk.injEq] at e <;> omega

noncomputable def edgeSq (g : Pt → ℝ) (a : Pt × Bool) : ℝ :=
  (g a.1 - g (if a.2 then east a.1 else north a.1))^2

theorem edge_sq {n r i : ℕ} (hi : i < 8*r) (g : Pt → ℝ) :
    (g (corner n r i) - g (corner n r (i+1)))^2 = edgeSq g (edgeBase n r i) := by
  have hs : (if (edgeBase n r i).2 then east (edgeBase n r i).1
        else north (edgeBase n r i).1) =
      if i < 4*r then corner n r (i+1) else corner n r i := by
    rw [edge_formula hi]
    unfold corner
    split_ifs <;> simp [east,north] at * <;> omega
  unfold edgeSq
  rw [hs]
  unfold edgeBase
  split_ifs <;> first | omega | ring

end MonArc

namespace MonArc

open Finset

theorem arc_bound {m i j : ℕ} (f : ℕ → ℝ) (hi : i ≤ j) (hj : j ≤ m) :
    (f i - f j)^2 ≤ (m : ℝ) * ∑ k ∈ range m, (f k - f (k+1))^2 := by
  let d := fun k => f k - f (k+1)
  have tel : ∑ k ∈ (range j \ range i), d k = f i - f j := by
    have e (n : ℕ) : ∑ k ∈ range n, d k = f 0 - f n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,ih]; unfold d; ring
    rw [sum_sdiff_eq_sub (range_mono hi), e, e]
    ring
  have hs : range j \ range i ⊆ range m := (sdiff_subset).trans (range_mono hj)
  have hh := sum_mul_sq_le_sq_mul_sq (range j \ range i) (fun _ => (1:ℝ)) d
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, tel] at hh
  refine hh.trans (mul_le_mul ?_ ?_ (sum_nonneg fun k _ => sq_nonneg _) (by positivity))
  · exact_mod_cast (card_le_card hs).trans_eq (card_range m)
  · exact sum_le_sum_of_subset_of_nonneg hs fun k _ _ => sq_nonneg _

def rings (n : ℕ) := (Icc 1 (3*n)).sigma fun r => range (8*r)

lemma rings_mem {n : ℕ} {a : Sigma (fun _ : ℕ => ℕ)} :
    a ∈ rings n ↔ (1 ≤ a.1 ∧ a.1 ≤ 3*n) ∧ a.2 < 8*a.1 := by
  simp [rings]

theorem shells_cover (n : ℕ) :
    box (2*n) ⊆ insert ((n:ℤ), (0:ℤ))
      ((rings n).image fun a => corner n a.1 a.2) := by
  rintro ⟨x,y⟩ h
  simp only [box,axis,mem_product,mem_Icc] at h
  by_cases hz : (x,y) = ((n:ℤ), (0:ℤ))
  · exact mem_insert.mpr (Or.inl hz)
  simp only [Prod.mk.injEq] at hz
  let r := max (x-n).natAbs y.natAbs
  have hr : 0 < r := by unfold r; omega
  have hu : r ≤ 3*n := by unfold r; omega
  have hs : shell n r (x,y) := by simp only [shell, r]; omega
  obtain ⟨i,hi,hp⟩ := on_corner hr hs
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨⟨r,i⟩,rings_mem.mpr
    ⟨⟨hr,hu⟩,mem_range.mp hi⟩,hp⟩))

theorem edge_sum (n R : ℕ) (g : Pt → ℝ) (hR : 4*n ≤ R) :
    ∑ a ∈ rings n, edgeSq g (edgeBase n a.1 a.2) ≤ Energy R g := by
  let E := fun a : Sigma (fun _ : ℕ => ℕ) => edgeBase n a.1 a.2
  have hi : Set.InjOn E (rings n) := by
    rintro ⟨r,i⟩ h ⟨s,j⟩ h' e
    have hri : i < 8*r := (rings_mem.mp h).2
    have hsj : j < 8*s := (rings_mem.mp h').2
    change edgeBase n r i = edgeBase n s j at e
    have hr := edge_shell (n:=n) hri
    rw [e] at hr
    have hrs := unique_shell hr (edge_shell hsj)
    subst s
    rw [edge_inj hri hsj e]
  have hs : (rings n).image E ⊆ box R ×ˢ ({true,false} : Finset Bool) := by
    intro p hp
    obtain ⟨⟨r,i⟩,ha,rfl⟩ := mem_image.mp hp
    have ht : r ≤ 3*n := (rings_mem.mp ha).1.2
    have hu : i < 8*r := (rings_mem.mp ha).2
    have hm := edge_shell (n:=n) hu
    unfold shell at hm
    refine mem_product.mpr ⟨?_, ?_⟩
    · change (edgeBase n r i).1 ∈ box R
      simp only [box,axis,mem_product,mem_Icc]
      omega
    · cases (E ⟨r,i⟩).2 <;> simp
  have ht := sum_le_sum_of_subset_of_nonneg (f:=edgeSq g) hs
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image hi, sum_product] at ht
  simpa [Energy,E,edgeSq] using ht

theorem shell_estimate (n R : ℕ) (g : Pt → ℝ) (hR : 4*n ≤ R)
    (hz : ∀ r ≤ 3*n, ∃ p : Pt, shell n r p ∧ g p = 0) :
    ∑ p ∈ box (2*n), g p ^ 2 ≤ 1000*(n:ℝ)^2 * Energy R g := by
  let F := fun a : Sigma (fun _ : ℕ => ℕ) => corner n a.1 a.2
  have hc : g ((n:ℤ),0) = 0 := by
    obtain ⟨⟨x,y⟩,hs,hg⟩ := hz 0 (by omega)
    simp only [shell] at hs
    have eq : (x,y) = ((n:ℤ),0) := by ext <;> simp <;> omega
    rwa [eq] at hg
  have hi : ((n:ℤ),0) ∉ (rings n).image F := by
    intro he
    obtain ⟨a,ha,h⟩ := mem_image.mp he
    obtain ⟨⟨hr,_⟩,hj⟩ := rings_mem.mp ha
    have hsh : shell n a.1 (F a) := corner_shell hj.le
    rw [h] at hsh
    simp only [shell] at hsh
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun p => g p ^ 2)
    (shells_cover n) (fun _ _ _ => sq_nonneg _)
  rw [sum_insert hi, hc, zero_pow (by decide : 2 ≠ 0), zero_add] at ht
  refine ht.trans ?_
  refine (sum_image_le_of_nonneg (f:=fun p => g p ^ 2) (fun _ _ => sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (edge_sum n R g hR) (by positivity))
  unfold rings
  rw [sum_sigma, sum_sigma, mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨hr,hu⟩ := mem_Icc.mp hr
  obtain ⟨p,hp,hg⟩ := hz r hu
  obtain ⟨j,hj,h⟩ := on_corner hr hp
  rw [← h] at hg
  let f := fun i => g (corner n r i)
  let d := fun i => edgeSq g (edgeBase n r i)
  have hd : 0 ≤ ∑ i ∈ range (8*r), d i := sum_nonneg fun i _ => sq_nonneg _
  have hs : ∀ i ∈ range (8*r), f i ^ 2 ≤ ((8*r : ℕ):ℝ) * ∑ k ∈ range (8*r), d k := by
    intro i hi'
    have hi' := (mem_range.mp hi').le
    have hj' := (mem_range.mp hj).le
    have hf : f j = 0 := hg
    have he : ∑ k ∈ range (8*r), (f k - f (k+1))^2 = ∑ k ∈ range (8*r), d k :=
      sum_congr rfl fun k hk => edge_sq (mem_range.mp hk) g
    rcases le_total i j with l|l
    · simpa only [hf, sub_zero, he] using arc_bound f l hj'
    · simpa only [hf, zero_sub, neg_sq, he] using arc_bound f l hi'
  refine (sum_le_sum hs).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd
  have hu' : (r:ℝ) ≤ 3*n := by exact_mod_cast hu
  push_cast
  nlinarith [mul_self_le_mul_self (by positivity) hu']

end MonArc
