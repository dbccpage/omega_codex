import Gln.GaussianModel.AllRanks.Chain.Valuation.Sharp
import Gln.GaussianModel.AllRanks.Chain.Valuation.GreenFunctionDeterminesBall

noncomputable section

namespace Grand.Chain.Same

open MeasureTheory 𝔸 Set

variable {n j : ℕ} {c c' : Chain n} (N : Window) (M : ℕ) [NeZero M] (h : Same c c')
include h

protected theorem measure : c.measure M = c'.measure M := funext fun t => by
  obtain s | p := c.z_nonneg.eq_or_lt'
  · exact h.measure_eq_of_sharp s M t
  obtain ⟨_, b, k⟩ := c.exists_isBlurred p
  obtain ⟨_, b', k'⟩ := c'.exists_isBlurred (h.z ▸ p)
  rw [k.measure_eq, k'.measure_eq, h.z, SmoothedBallAction.flow_congr (k.measure_eq_of_G k' h.G)]

protected theorem isBlurred {b : BlurredBall n j} (k : c.IsSmoothedChain b) : c'.IsSmoothedChain b :=
  .of_measure (h.z ▸ k.z_pos) fun t => by rw [← h.z, ← h.measure 1, k.measure_eq]

protected theorem times : c.times M = c'.times M := by ext; simp only [mem_times_iff_measure, h.measure M]

protected theorem mass : c.mass M = c'.mass M := by ext; simp only [mass_apply, h.measure M]

protected theorem before : c.before M = c'.before M := by ext; simp only [Chain.before, h.mass M]

protected theorem late : c.late = c'.late := LinearMap.ext fun φ => by
  have z : ∫ x, (φ - (∫ x, φ x) • Test.mirror (origin n)) x = 0 := by rw [← Test.mass_apply, map_sub, map_smul]; simp
  have e := c.G_eq 1 0 z
  rw [h.G, h.before 1, h.mass 1, c'.G_eq 1 0 z, add_right_inj] at e
  simpa using e.symm

protected theorem core : c.core = c'.core := by ext; simp only [mem_core_iff_tailPart_translate, h.late]

protected theorem group : c.group M = c'.group M := funext fun t => by
  by_cases m : t ∈ c.times M
  · ext; rw [c.mem_group_iff_before M m, c'.mem_group_iff_before M (h.times M ▸ m), h.before M, h.G]
  · rw [c.group_of_notMem M m, c'.group_of_notMem M (h.times M ▸ m), h.core]

protected theorem atoms : c.atoms N = c'.atoms N := funext fun t => by simp only [Chain.atoms, h.group N.mod]

protected theorem ball : c.ball N = c'.ball N := funext fun t => by
  obtain s | p := c.z_nonneg.eq_or_lt'
  · rw [c.ball_of_sharp N s, c'.ball_of_sharp N (h.z ▸ s), h.atoms N]
  obtain ⟨_, b, k⟩ := c.exists_isBlurred p
  rw [k.ball_eq, (h.isBlurred k).ball_eq, h.z]

protected theorem total : c.total N = c'.total N := by ext; simp only [Chain.total, h.times N.mod, h.ball N]

end Grand.Chain.Same
