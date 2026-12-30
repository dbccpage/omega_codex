import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ExponentialDecay

namespace FormsAsCovers.Summit.Exact.Steady
open FormsAsCovers.Infinity FormsAsCovers.Infinity.True.Single
variable {P ι : Type} {Y : Tests.Space P} {m : ℕ} {F : Norm.Setup Y}

structure IsCorrection (V : P → ℝ) (A : ι → Norm.Atlas (m + 2) F.toFibre) (b : ℂ) (Δ : ι → ℂ → Point (m + 2) → Norm.Jet (m + 2)) (G : ℕ → ι → List (Norm.Term F (m + 1))) : Prop where
  dies (j k) : ∀ a ∈ G j k, IsNegligibleCoordinate (A k) a.f
  close (j k) : ∀ x ∈ (A k).points (sector A b V), ∀ c ∈ roots b, ‖detAt x - c‖ ≤ ‖b‖ / 8 →
    ∃ w, (A k).Presents x (G j k) w ∧ (A k).JetLE x (m + 1) (Δ k c x - Norm.jet w x) (1 / (j + 1))

end FormsAsCovers.Summit.Exact.Steady
