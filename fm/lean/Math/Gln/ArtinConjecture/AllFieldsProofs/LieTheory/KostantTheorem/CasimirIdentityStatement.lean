import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WedgeContractionStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def KosHom2M : Prop :=
  CanonicalAnticommutationRelations → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (r a b : ℕ) (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r), GlRel (E t) → ∀ (φ : Finset (Fin (r * (a * b))) → V),
    (2 : ℂ) • homotopyLaplacianBlock E t φ = pw (cas (E t)) φ - leviCasimirBlock E t φ

end ArtinAllFieldsProofs.P3_11
