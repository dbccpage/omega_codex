import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part01

noncomputable section
namespace ProPGrothendieck.ProTwoSectionsEllipticCurve
open IntermediateField
def SectionsOverRatToModel : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (x y : Ω) [IsGalois ℚ⟮x, y⟯ Ω] (D : Subgroup (AuxiliaryObject₇ x y)), IsClosed (D : Set (AuxiliaryObject₇ x y)) → D ⊔ Ge ℚ⟮x, y⟯ = ⊤ → ((∀ V : ValuationSubring Ω, x ∈ V → y ∈ V) → GeometricProTwoKernel x y ≤ MaxProTwoQuotientKernel (Im x y)) ∧
  (∀ U : Subgroup (AuxiliaryObject₇ x y), U.Normal → IsOpen (U : Set (AuxiliaryObject₇ x y)) → (∃ e, U.index = 2 ^ e) → (∀ γ ∈ D, γ ∈ OverInertiaAwayFromTwo x y → γ ∈ U) → D ⊓ MaxProTwoQuotientKernel (OverInertiaAwayFromTwo x y) ≤ U) ∧ ((∀ γ ∈ D, γ ∈ OverInertiaAwayFromTwo x y → γ ∈ MaxProTwoQuotientKernel (Im x y)) → IsModelSectionPreimage (D ⊔ MaxProTwoQuotientKernel (Im x y)))
def OfS : Prop := GroupOfPlaceOverPoint → SectionsOverRatToModel → SubfieldExists → MM
end ProPGrothendieck.ProTwoSectionsEllipticCurve
