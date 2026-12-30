import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.Augmentation
set_option autoImplicit false
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinGaloisProofs.HomComplexMatrixModel
open IntegralDuality IntegralDuality.IntegralCochainIdentification
variable {Γ : Type} [Group Γ] {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)

local instance (priority := high) repModZ (P : Rep.{0} ℤ Γ) : Module ℤ P.V := P.hV2

def scE (c : R) : intRep₂ ρ ⟶ intRep₂ ρ :=
  Rep.ofHom ⟨{ toFun := fun v : M => c • v, map_add' := smul_add c, map_smul' := fun n v => smul_comm c n v },
    fun g => LinearMap.ext fun v => ((ρ g).map_smul c v).symm⟩

theorem scalarEndomorphism_apply (c : R) (v : M) : (scE ρ c).hom v = c • v := rfl

instance homMod (P : Rep ℤ Γ) : Module R (P ⟶ intRep₂ ρ) where
  smul c f := f ≫ scE ρ c
  one_smul f := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => one_smul R (f.hom x)))
  mul_smul a b f := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => mul_smul a b (f.hom x)))
  smul_zero c := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => smul_zero c))
  smul_add c f g := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => smul_add c (f.hom x) (g.hom x)))
  add_smul a b f := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => add_smul a b (f.hom x)))
  zero_smul f := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => zero_smul R (f.hom x)))

theorem smul_hom_apply {P : Rep ℤ Γ} (c : R) (f : P ⟶ intRep₂ ρ) (x : P) : (c • f).hom x = c • f.hom x := rfl

def pre {P Q : Rep ℤ Γ} (f : P ⟶ Q) : (Q ⟶ intRep₂ ρ) →ₗ[R] (P ⟶ intRep₂ ρ) where
  toFun h := f ≫ h
  map_add' a b := Preadditive.comp_add _ _ _ _ _ _
  map_smul' c h := (Category.assoc f h (scE ρ c)).symm

def Phi : Rep ℤ Γ ⥤ (ModuleCat R)ᵒᵖ where
  obj P := Opposite.op (ModuleCat.of R (P ⟶ intRep₂ ρ))
  map f := (ModuleCat.ofHom (pre ρ f)).op
  map_id P := Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun h => Category.id_comp h))
  map_comp f g := Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun h => Category.assoc f g h))

instance : (Phi ρ).Additive where
  map_add {P Q f g} := Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun h => Preadditive.add_comp _ _ _ f g h))

set_option backward.isDefEq.respectTransparency.types false in
def homCochainComplex (P : ChainComplex (Rep ℤ Γ) ℕ) : CochainComplex (ModuleCat R) ℕ :=
  (((Phi ρ).mapHomologicalComplex _).obj P).unop

def homComplexHomotopyEquiv {P Q : ChainComplex (Rep ℤ Γ) ℕ} (e : HomotopyEquiv P Q) : HomotopyEquiv (homCochainComplex ρ Q) (homCochainComplex ρ P) := by
  let e' := (Phi ρ).mapHomotopyEquiv e
  exact
  { hom := (HomologicalComplex.unopFunctor _ _).map e'.hom.op
    inv := (HomologicalComplex.unopFunctor _ _).map e'.inv.op
    homotopyHomInvId := (Homotopy.unop e'.homotopyInvHomId).trans (Homotopy.ofEq (by simp; rfl))
    homotopyInvHomId := (Homotopy.unop e'.homotopyHomInvId).trans (Homotopy.ofEq (by simp; rfl)) }

end ArtinGaloisProofs.HomComplexMatrixModel
