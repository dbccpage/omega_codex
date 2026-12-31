import Gln.GaussianModel.FiniteCovers.Rigidity.Defs
import Gln.GaussianModel.FiniteCovers.Rigidity.LipschitzFunctions
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.SlidingFunctions Filter MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z)
  {𝕜 : Type} [NormedField 𝕜] [MeasurableSpace 𝕜]

structure Possible (z : ℕ → Z) (ψ : ℕ → Z → 𝕜) (φ : Z → 𝕜) : Prop where
  measurable : Measurable φ
  bounded : IsLocallyBounded φ
  le {κ} : IsRegion κ → ∀ ε > 0, ∃ η > 0, ∀ H : Z → 𝕜 → ℝ, (∀ x, Continuous (H · x)) → (∀ ζ, LipschitzWith 1 (H ζ)) →
    (∀ ζ x, H ζ x ∈ Set.Icc 0 1) → (∃ᶠ j in atTop, T.total (fun ζ => κ ζ * H ζ (ψ j (ζ * z j))) (z j) ≤ η) → ∫ ζ, κ ζ * H ζ (φ ζ) ≤ ε

end FiniteCoverTheory.Rigid
