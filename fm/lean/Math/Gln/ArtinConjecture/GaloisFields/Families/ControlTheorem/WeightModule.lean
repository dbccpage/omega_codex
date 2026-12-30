import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologicalWeights.Sigma
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ControlWeightModule
open DworkFamily.St (Ql)
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {lam : RegularWeightTuple D}

def ComplexTensorSpan (W : LowestWeightDataChoice D lam) : Type := ↥(WeylModuleTensorSpan W)

instance instAddCommGroupCarrier₂ (W : LowestWeightDataChoice D lam) : AddCommGroup (ComplexTensorSpan W) := inferInstanceAs (AddCommGroup ↥(WeylModuleTensorSpan W))

instance instMod (W : LowestWeightDataChoice D lam) : Module ℂ (ComplexTensorSpan W) :=
  Module.compHom ↥(WeylModuleTensorSpan W) (B.iC.symm : ℂ →+* Ql B.p)

def tensorSpanPadicAction (W : LowestWeightDataChoice D lam) (γ : GL (Fin D.N) D.K) : ↥(WeylModuleTensorSpan W) →ₗ[Ql B.p] ↥(WeylModuleTensorSpan W) :=
  (weylModuleRationalRepresentation D W γ).restrict fun x hx => ArtinGaloisProofs.CoefficientRepMembership.coefficient_rep_mem_subspace W (diagonalPadicEmbedding D γ) x hx

def lC (W : LowestWeightDataChoice D lam) (f : ↥(WeylModuleTensorSpan W) →ₗ[Ql B.p] ↥(WeylModuleTensorSpan W)) : ComplexTensorSpan W →ₗ[ℂ] ComplexTensorSpan W where
  toFun x := (f (show ↥(WeylModuleTensorSpan W) from x) : ComplexTensorSpan W)
  map_add' x y := f.map_add (show ↥(WeylModuleTensorSpan W) from x) (show ↥(WeylModuleTensorSpan W) from y)
  map_smul' c x := f.map_smul (B.iC.symm c) (show ↥(WeylModuleTensorSpan W) from x)

def sig (W : LowestWeightDataChoice D lam) : Representation ℂ (GL (Fin D.N) D.K) (ComplexTensorSpan W) where
  toFun γ := lC W (tensorSpanPadicAction W γ)
  map_one' := by
    refine LinearMap.ext fun x => ?_
    show (⟨weylModuleRationalRepresentation D W 1 (show ↥(WeylModuleTensorSpan W) from x).1, _⟩ : ↥(WeylModuleTensorSpan W)) = (show ↥(WeylModuleTensorSpan W) from x)
    exact Subtype.ext (by simp)
  map_mul' γ δ := by
    refine LinearMap.ext fun x => ?_
    show (⟨weylModuleRationalRepresentation D W (γ * δ) (show ↥(WeylModuleTensorSpan W) from x).1, _⟩ : ↥(WeylModuleTensorSpan W)) =
      ⟨weylModuleRationalRepresentation D W γ (weylModuleRationalRepresentation D W δ (show ↥(WeylModuleTensorSpan W) from x).1), _⟩
    exact Subtype.ext (by simp)

def eV (W : LowestWeightDataChoice D lam) : PureTensorSpan₂ W →ₛₗ[(B.iC : Ql B.p →+* ℂ)] ComplexTensorSpan W where
  toFun x := (show ↥(WeylModuleTensorSpan W) from x : ComplexTensorSpan W)
  map_add' _ _ := rfl
  map_smul' a x := by
    show (a • (show ↥(WeylModuleTensorSpan W) from x) : ↥(WeylModuleTensorSpan W)) = (B.iC.symm (B.iC a)) • (show ↥(WeylModuleTensorSpan W) from x)
    rw [RingEquiv.symm_apply_apply]

lemma eV_bij (W : LowestWeightDataChoice D lam) : Function.Bijective (eV W) :=
  ⟨fun _ _ h => h, fun y => ⟨(show ↥(WeylModuleTensorSpan W) from y), rfl⟩⟩

lemma eV_int (W : LowestWeightDataChoice D lam) (γ : GL (Fin D.N) D.K) (v v' : PureTensorSpan₂ W)
    (h : (v' : AmbientWeightTensorSpace W) = WeylModulePadicRepresentation W (pPart D (iK D γ)) (v : AmbientWeightTensorSpace W)) : eV W v' = sig W γ (eV W v) := by
  show (show ↥(WeylModuleTensorSpan W) from v') = (⟨weylModuleRationalRepresentation D W γ (v : AmbientWeightTensorSpace W), _⟩ : ↥(WeylModuleTensorSpan W))
  exact Subtype.ext h

lemma sigOf (W : LowestWeightDataChoice D lam) : ArtinGalois.CuspidalCohomologyInputs.SigOfV D lam (sig W) :=
  ⟨W, AddEquiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩

end ArtinGaloisProofs.ControlWeightModule

theorem ArtinGalois.Fam.tensorModelIsAlgebraicForm_holds : ArtinGalois.Fam.TensorModelIsAlgebraicForm := by
  unfold ArtinGalois.Fam.TensorModelIsAlgebraicForm
  intro B D lam W
  obtain ⟨wt, hwt⟩ := ArtinGalois.CuspidalCohomologyInputs.coefficientModuleIsAlgebraic_holds D lam (ArtinGaloisProofs.ControlWeightModule.sig W) (ArtinGaloisProofs.ControlWeightModule.sigOf W)
  exact ⟨wt, ArtinGaloisProofs.ControlWeightModule.ComplexTensorSpan W, inferInstance, inferInstance, ArtinGaloisProofs.ControlWeightModule.sig W, ArtinGaloisProofs.ControlWeightModule.eV W, hwt,
    ArtinGaloisProofs.ControlWeightModule.eV_bij W, ArtinGaloisProofs.ControlWeightModule.eV_int W⟩
