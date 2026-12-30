import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.TensorDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Simplicial
open scoped TensorProduct

section PiBaseChange
variable {W k : Type} [CommRing W] [CommRing k] [Algebra W k] {ι : Type} [Fintype ι]
  {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module W (M i)] [∀ i, Module.Free W (M i)]

def piBaseChange : k ⊗[W] (⨂[W] i, M i) ≃ₗ[k] ⨂[k] i, (k ⊗[W] M i) :=
  (Algebra.TensorProduct.basis k (Basis.piTensorProduct fun i => Module.Free.chooseBasis W (M i))).equiv
    (Basis.piTensorProduct fun i => Algebra.TensorProduct.basis k (Module.Free.chooseBasis W (M i))) (Equiv.refl _)

theorem piBaseChange_tmul (c : k) (m : ∀ i, M i) :
    piBaseChange (c ⊗ₜ[W] (⨂ₜ[W] i, m i)) = c • ⨂ₜ[k] i, ((1 : k) ⊗ₜ[W] m i) := by
  classical
  set B1 := Algebra.TensorProduct.basis k (Basis.piTensorProduct fun i => Module.Free.chooseBasis W (M i))
  set B2 := Basis.piTensorProduct fun i => Algebra.TensorProduct.basis k (Module.Free.chooseBasis W (M i))
  have hmap : B1.map (piBaseChange (W := W) (k := k) (M := M)) = B2 := by
    refine Module.Basis.eq_of_apply_eq fun p => ?_
    rw [Module.Basis.map_apply]
    exact Module.Basis.equiv_apply _ _ _ _
  have hrepr : ∀ x, B2.repr (piBaseChange x) = B1.repr x := by
    intro x
    rw [← hmap, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [B2.ext_elem_iff]
  intro p
  rw [hrepr]
  simp only [B1, B2, Algebra.TensorProduct.basis_repr_tmul, Basis.piTensorProduct_repr_tprod_apply,
    map_smul, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, one_smul]
  rw [map_prod]

theorem piBaseChange_naturality {M' : ι → Type} [∀ i, AddCommGroup (M' i)] [∀ i, Module W (M' i)]
    [∀ i, Module.Free W (M' i)] (g : ∀ i, M i →ₗ[W] M' i) :
    (piBaseChange (k := k) (M := M')).toLinearMap ∘ₗ (PiTensorProduct.map g).baseChange k =
      PiTensorProduct.map (fun i => (g i).baseChange k) ∘ₗ (piBaseChange (k := k) (M := M)).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun c t => ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a m =>
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe, PiTensorProduct.map_tprod,
      piBaseChange_tmul, piBaseChange_tmul, map_smul, PiTensorProduct.map_tprod]
    simp only [LinearMap.baseChange_tmul]
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
    rw [hx, hy]

end PiBaseChange

section Simplicial
variable {W k : Type} [CommRing W] [CommRing k] (ρ : W →+* k) {ι : Type} [Fintype ι]

abbrev wk : SimplicialObject (ModuleCat.{0} W) ⥤ SimplicialObject (ModuleCat.{0} k) :=
  (SimplicialObject.whiskering _ _).obj (ModuleCat.extendScalars ρ)

set_option backward.isDefEq.respectTransparency.types false in
def redLevelIso (X : ι → SimplicialObject (ModuleCat.{0} W)) [∀ i n, Module.Free W ((X i).obj n)]
    (n : SimplexCategoryᵒᵖ) :
    ((wk ρ).obj (tens X)).obj n ≅ (tens (fun i => (wk ρ).obj (X i))).obj n :=
  letI := ρ.toAlgebra
  (piBaseChange (W := W) (k := k) (M := fun i => ((X i).obj n : Type))).toModuleIso

set_option backward.isDefEq.respectTransparency.types false in
theorem redLevelIso_naturality (X : ι → SimplicialObject (ModuleCat.{0} W)) [∀ i n, Module.Free W ((X i).obj n)]
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    ((wk ρ).obj (tens X)).map θ ≫ (redLevelIso ρ X n).hom =
      (redLevelIso ρ X m).hom ≫ (tens (fun i => (wk ρ).obj (X i))).map θ := by
  let := ρ.toAlgebra
  ext1
  exact piBaseChange_naturality (k := k) (fun i => ((X i).map θ).hom)

def redTensIso (X : ι → SimplicialObject (ModuleCat.{0} W)) [∀ i n, Module.Free W ((X i).obj n)] :
    (wk ρ).obj (tens X) ≅ tens (fun i => (wk ρ).obj (X i)) :=
  NatIso.ofComponents (redLevelIso ρ X) (fun θ => redLevelIso_naturality ρ X θ)

set_option backward.isDefEq.respectTransparency.types false in
theorem redTensIso_naturality {X Y : ι → SimplicialObject (ModuleCat.{0} W)} [∀ i n, Module.Free W ((X i).obj n)]
    [∀ i n, Module.Free W ((Y i).obj n)] (f : ∀ i, X i ⟶ Y i) :
    (wk ρ).map (tensMap f) ≫ (redTensIso ρ Y).hom = (redTensIso ρ X).hom ≫ tensMap (fun i => (wk ρ).map (f i)) := by
  let := ρ.toAlgebra
  ext n : 2
  exact piBaseChange_naturality (k := k) (fun i => ((f i).app n).hom)

theorem scalarExtension_map_tensMap {X Y : ι → SimplicialObject (ModuleCat.{0} W)} [∀ i n, Module.Free W ((X i).obj n)]
    [∀ i n, Module.Free W ((Y i).obj n)] (f : ∀ i, X i ⟶ Y i) :
    (wk ρ).map (tensMap f) =
      (redTensIso ρ X).hom ≫ tensMap (fun i => (wk ρ).map (f i)) ≫ (redTensIso ρ Y).inv := by
  rw [← Category.assoc, ← redTensIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Simplicial

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
