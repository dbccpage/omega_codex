import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MatrixHypotheses

namespace ArtinSoluble.R

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

def Slice.HasMatrices (X : Slice D) : Prop :=
  ∀ S, D.IsGoodModulus S → ∃ (S₀ : Set (Place p)) (_ : IsFiniteZpModule p (D.T S₀)), S ⊆ S₀ ∧ D.IsGoodModulus S₀ ∧
    D.CStable S₀ ∧ Nonempty (Matrices X S₀ (algebraMap (Iwasawa X.Λ (D.T S₀)) (X.𝔬 (D.T S₀))))

structure Slice.Imports (X : Slice D) : Prop where
  laws : X.Laws
  matrices : X.HasMatrices

end ArtinSoluble.R
