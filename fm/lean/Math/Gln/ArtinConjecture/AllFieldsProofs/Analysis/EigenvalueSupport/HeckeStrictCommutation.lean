import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.HeckeComm
open ArtinAllFields.EF ArtinAllFields.EF.Sh CategoryTheory _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) (S : F.Lev) {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem op_hecke_comm (x : StageRingProduct R →+* A) (𝒜 : ℕ → Set (Pos D.K)) (V : Tower N D.K R) (v v' : F.Prime) (i i' : ℕ) :
    (D.op x 𝒜 (D.hecke N S R v i)).app V ≫ (D.op x 𝒜 (D.hecke N S R v' i')).app V =
      (D.op x 𝒜 (D.hecke N S R v' i')).app V ≫ (D.op x 𝒜 (D.hecke N S R v i)).app V := by
  have e : D.hecke N S R v' i' * D.hecke N S R v i = D.hecke N S R v i * D.hecke N S R v' i' :=
    funext fun j => ExactFreeChains.hecke_comm (FixedFieldPlaces.isLev D S j.2) _ _ i' i
  have h : D.op x 𝒜 (D.hecke N S R v' i') * D.op x 𝒜 (D.hecke N S R v i) = D.op x 𝒜 (D.hecke N S R v i) * D.op x 𝒜 (D.hecke N S R v' i') := by
    exact (patchOp_mul _ _ _ _ _ _ _).symm.trans ((congrArg (fun T => D.op x 𝒜 T) e).trans (patchOp_mul _ _ _ _ _ _ _))
  exact congrArg (fun T => T.app V) h

end ArtinAllFieldsProofs.InducedTowerSupport.HeckeComm
