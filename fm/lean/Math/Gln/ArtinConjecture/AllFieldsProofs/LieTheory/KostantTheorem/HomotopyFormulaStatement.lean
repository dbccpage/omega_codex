import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WedgeContractionStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def KosHom1M : Prop :=
  CanonicalAnticommutationRelations → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (r a b : ℕ) (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (φ : Finset (Fin (r * (a * b))) → V), BlocksCommute E →
    multiBlockKoszulDifferential E (∑ t : Fin r, hKt E t φ) + ∑ t : Fin r, hKt E t (multiBlockKoszulDifferential E φ) = ∑ t : Fin r, homotopyLaplacianBlock E t φ

end ArtinAllFieldsProofs.P3_11
