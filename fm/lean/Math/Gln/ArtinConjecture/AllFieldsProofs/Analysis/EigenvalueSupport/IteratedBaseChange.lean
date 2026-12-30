import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsProofs.InducedTowerSupport.BaseChangeComposite
open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

def tensObj (x : A →+* B) (f : B →+* C) (M : ModuleCat.{0} A) :
    (ArtinAllFields.OperatorCalculus.tens (f.comp x)).F.obj M ≅ (ArtinAllFields.OperatorCalculus.tens f).F.obj ((ArtinAllFields.OperatorCalculus.tens x).F.obj M) :=
  letI := x.toAlgebra
  letI := f.toAlgebra
  letI := (f.comp x).toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).symm.toModuleIso

theorem tensObj_natural (x : A →+* B) (f : B →+* C) {M N : ModuleCat.{0} A} (g : M ⟶ N) :
    (ArtinAllFields.OperatorCalculus.tens (f.comp x)).F.map g ≫ (tensObj x f N).hom =
      (tensObj x f M).hom ≫ (ArtinAllFields.OperatorCalculus.tens f).F.map ((ArtinAllFields.OperatorCalculus.tens x).F.map g) := by
  let : Algebra A B := x.toAlgebra
  let : Algebra B C := f.toAlgebra
  let : Algebra A C := (f.comp x).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul c m => rfl
  | add a b ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)

def baseChangeCompComplexIso (x : A →+* B) (f : B →+* C) : (ArtinAllFields.OperatorCalculus.tens (f.comp x)).cx ≅ (ArtinAllFields.OperatorCalculus.tens x).cx ⋙ (ArtinAllFields.OperatorCalculus.tens f).cx :=
  NatIso.ofComponents
    (fun Y => HomologicalComplex.Hom.isoOfComponents (fun i => tensObj x f (Y.X i))
      fun i j _ => (tensObj_natural x f (Y.d i j)).symm)
    fun g => HomologicalComplex.Hom.ext (funext fun i => tensObj_natural x f (g.f i))

end ArtinAllFieldsProofs.InducedTowerSupport.BaseChangeComposite
end
