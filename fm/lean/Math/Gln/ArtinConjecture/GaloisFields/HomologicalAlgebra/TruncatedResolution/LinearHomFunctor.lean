import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.TensorResolution
open CategoryTheory
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.HomComplexBarResolution
open IntegralDuality IntegralDuality.KerImHomotopyInvariance IntegralDuality.FreeResolutionFromExactness IntegralDuality.IntegralCochainIdentification

section
variable {C : Type*} [Category C] [Preadditive C]
instance preadditiveYonedaObj_additive (Y : C) : (preadditiveYonedaObj Y).Additive where
  map_add := by intros; ext; simp; rfl
end

variable {Γ : Type} [Group Γ] {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)

def sE (r : R) : intRep₂ ρ ⟶ intRep₂ ρ :=
  Rep.ofHom ⟨(r • LinearMap.id : M →ₗ[R] M).toAddMonoidHom.toIntLinearMap, fun g => by
    ext v; simp [intRepresentation]⟩

theorem smulEndomorphism_apply (r : R) (v : M) : (sE ρ r).hom v = r • v := rfl

def phi : R →+* End (intRep₂ ρ) where
  toFun := sE ρ
  map_one' := Rep.hom_ext (by ext v; change (1 : R) • v = v; exact one_smul R v)
  map_mul' a b := Rep.hom_ext (by ext v; change (a * b) • v = a • (b • v); exact mul_smul a b v)
  map_zero' := Rep.hom_ext (by ext v; change (0 : R) • v = 0; exact zero_smul R v)
  map_add' a b := Rep.hom_ext (by ext v; change (a + b) • v = a • v + b • v; exact add_smul a b v)

def Phi : (Rep.{0} ℤ Γ)ᵒᵖ ⥤ ModuleCat.{0} R :=
  preadditiveYonedaObj (intRep₂ ρ) ⋙ ModuleCat.restrictScalars (phi ρ)

instance : (Phi ρ).Additive := by unfold Phi; infer_instance

def cx (K : ChainComplex (Rep.{0} ℤ Γ) ℕ) : CochainComplex (ModuleCat.{0} R) ℕ :=
  (((Phi ρ).rightOp.mapHomologicalComplex _).obj K).unop

def cochainHomotopyEquivOfChain {P Q : ChainComplex (Rep.{0} ℤ Γ) ℕ} (e : HomotopyEquiv P Q) : HomotopyEquiv (cx ρ Q) (cx ρ P) := by
  let F := (Phi ρ).rightOp
  let e' := F.mapHomotopyEquiv e
  exact
  { hom := (HomologicalComplex.unopFunctor _ _).map e'.hom.op
    inv := (HomologicalComplex.unopFunctor _ _).map e'.inv.op
    homotopyHomInvId := (Homotopy.unop e'.homotopyInvHomId).trans (Homotopy.ofEq (by simp; rfl))
    homotopyInvHomId := (Homotopy.unop e'.homotopyHomInvId).trans (Homotopy.ofEq (by simp; rfl)) }

theorem cx_X_eq_Phi_obj (K : ChainComplex (Rep.{0} ℤ Γ) ℕ) (i : ℕ) : (cx ρ K).X i = (Phi ρ).obj (Opposite.op (K.X i)) := rfl

theorem homComplex_d_apply (K : ChainComplex (Rep.{0} ℤ Γ) ℕ) (i j : ℕ) (f : K.X j ⟶ intRep₂ ρ) :
    ((cx ρ K).d j i).hom f = K.d i j ≫ f := rfl

theorem Phi_smul (X : Rep.{0} ℤ Γ) (r : R) (f : (Phi ρ).obj (Opposite.op X)) (x : X) :
    (show X ⟶ intRep₂ ρ from r • f).hom x = r • (show X ⟶ intRep₂ ρ from f).hom x := rfl

def eqv (α : Type) : ((Phi ρ).obj (Opposite.op (Rep.free ℤ Γ α))) ≃ₗ[R] (α → M) where
  toFun f := Rep.freeLiftLEquiv ℤ Γ α (intRep₂ ρ) f
  invFun x := (Rep.freeLiftLEquiv ℤ Γ α (intRep₂ ρ)).symm x
  left_inv f := (Rep.freeLiftLEquiv ℤ Γ α (intRep₂ ρ)).symm_apply_apply f
  right_inv x := (Rep.freeLiftLEquiv ℤ Γ α (intRep₂ ρ)).apply_symm_apply x
  map_add' f g := map_add (Rep.freeLiftLEquiv ℤ Γ α (intRep₂ ρ)) f g
  map_smul' _ _ := rfl

end ArtinGaloisProofs.HomComplexBarResolution
