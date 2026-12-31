import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.Opposite
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Rep groupCohomology
namespace ArtinGaloisProofs.ShapiroCochainLevel

universe u

def homotopyEquivUnop {V : Type*} [Category V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}
    {F G : HomologicalComplex Vᵒᵖ c} (e : HomotopyEquiv F G) :
    HomotopyEquiv ((HomologicalComplex.unopFunctor V c).obj (Opposite.op G))
      ((HomologicalComplex.unopFunctor V c).obj (Opposite.op F)) where
  hom := (HomologicalComplex.unopFunctor V c).map e.hom.op
  inv := (HomologicalComplex.unopFunctor V c).map e.inv.op
  homotopyHomInvId := (Homotopy.ofEq (by rw [← Functor.map_comp, ← op_comp])).trans
    (e.homotopyInvHomId.unop.trans (Homotopy.ofEq (by rw [op_id, CategoryTheory.Functor.map_id])))
  homotopyInvHomId := (Homotopy.ofEq (by rw [← Functor.map_comp, ← op_comp])).trans
    (e.homotopyHomInvId.unop.trans (Homotopy.ofEq (by rw [op_id, CategoryTheory.Functor.map_id])))

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{u} k S)

def yonedaResHomotopyEquiv : HomotopyEquiv
    (((resFunctor S.subtype).mapProjectiveResolution (barResolution k G)).complex.linearYonedaObj k A)
    ((barResolution k S).complex.linearYonedaObj k A) :=
  homotopyEquivUnop ((((linearYoneda k (Rep k S)).obj A).rightOp).mapHomotopyEquiv
    (ProjectiveResolution.homotopyEquiv (barResolution k S)
      ((resFunctor S.subtype).mapProjectiveResolution (barResolution k G))))

def shapiroHomotopyEquiv : HomotopyEquiv (inhomogeneousCochains (coind S.subtype A)) (inhomogeneousCochains A) :=
  (HomotopyEquiv.ofIso (inhomogeneousCochainsIso (coind S.subtype A) ≪≫
    (linearYonedaObjResProjectiveResolutionIso (barResolution k G) A).symm)).trans
  ((yonedaResHomotopyEquiv S A).trans (HomotopyEquiv.ofIso (inhomogeneousCochainsIso A).symm))

end ArtinGaloisProofs.ShapiroCochainLevel
