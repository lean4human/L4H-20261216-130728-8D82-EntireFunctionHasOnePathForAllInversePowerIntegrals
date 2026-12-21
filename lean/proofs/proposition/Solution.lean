import Target
import EntirePath

theorem wishpool_solution : wishpool_target_prop := by
  intro f hf hn
  exact LogPath.escape f hf.continuous (LogPath.growth f hf hn) (LogPath.short f hf)
