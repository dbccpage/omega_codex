import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.HeckeStrictCommutation
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.Sh CategoryTheory _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) (S : F.Lev) {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem hecke_comm (x : StageRingProduct R →+* A) (𝒜 : ℕ → Set (Pos D.K)) (V : Tower N D.K R) (v v' : F.Prime) (i i' : ℕ) :
    ArtinAllFields.OperatorCalculus.Htpy ((D.op x 𝒜 (D.hecke N S R v i)).app V ≫ (D.op x 𝒜 (D.hecke N S R v' i')).app V)
      ((D.op x 𝒜 (D.hecke N S R v' i')).app V ≫ (D.op x 𝒜 (D.hecke N S R v i)).app V) := by
  rw [HeckeComm.op_hecke_comm D S x 𝒜 V v v' i i']
  exact ⟨.refl _⟩

end ArtinAllFieldsProofs.InducedTowerSupport
