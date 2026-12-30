import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.MultiBlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WedgeContractionStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open KosA KosM

def KosLeviM : Prop :=
  CanonicalAnticommutationRelations → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (r a b : ℕ) (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r), GlRel (E t) → ∀ (φ : Finset (Fin (r * (a * b))) → V),
    (∀ x1 x2 x3 x4 : Fin a, GxM E t x1 x2 (GxM E t x3 x4 φ) - GxM E t x3 x4 (GxM E t x1 x2 φ) =
      (if x2 = x3 then GxM E t x1 x4 φ else 0) - (if x4 = x1 then GxM E t x3 x2 φ else 0)) ∧
    ∀ y1 y2 y3 y4 : Fin b, GyM E t y1 y2 (GyM E t y3 y4 φ) - GyM E t y3 y4 (GyM E t y1 y2 φ) =
      (if y2 = y3 then GyM E t y1 y4 φ else 0) - (if y4 = y1 then GyM E t y3 y2 φ else 0)

end ArtinAllFieldsProofs.P3_11
