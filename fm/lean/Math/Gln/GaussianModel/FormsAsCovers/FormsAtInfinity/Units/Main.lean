import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.LocalFlatness

namespace FormsAsCovers.Infinity

theorem exists_polarises (n : ℕ) [NeZero n] (R : ℝ) : ∃ ρ K M₀, Polarises n R ρ K M₀ := by
  obtain ⟨ρ, K, c, M₀, m⟩ := Unit.exists_master n R
  have t (M) (l : M₀ ≤ M) (k : ℝ) (h : |k| ≤ 1) := m.touch M l le_rfl one_pos h
    (m.mild_of_jet (f := fun _ _ => 0) le_rfl fun _ _ => (Unit.Jet.const _ 0).mono (by simpa using m.gap_pos.le))
  exact ⟨ρ, K, M₀, m.pos, fun M l => (t M l 0 (by simp)).congr (g := fun _ => polar K) (by simp),
    fun M l => Unit.dominates_of_touch fun k h => (t M l k h.le).congr (by simp), m.smooth, m.atom, m.label, m.near, m.flat⟩

end FormsAsCovers.Infinity
