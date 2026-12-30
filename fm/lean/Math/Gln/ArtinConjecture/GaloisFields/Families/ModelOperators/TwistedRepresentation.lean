import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.CoefficientChange
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGalois.Fam.imageRingAlgebra

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

section bc
variable (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R]
  (φR : (chS f).range →+* R)
  (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)

def bcL : MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[c.O] MaW D c (DescendedBasicLattice c W0) R :=
  LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)

theorem coefficientChangeMap_eq_bcL : coefficientChangeMap₂ W0 f φR hφ = ⇑(bcL W0 f φR hφ) := rfl

theorem coefficientChangeMap_tmul (a : (chS f).range) (v : DescendedBasicLattice c W0) : coefficientChangeMap₂ W0 f φR hφ (a ⊗ₜ[c.O] v) = φR a ⊗ₜ[c.O] v := rfl

theorem coefficientChangeMap_add₂ (X Y : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (X + Y) = coefficientChangeMap₂ W0 f φR hφ X + coefficientChangeMap₂ W0 f φR hφ Y := by
  rw [coefficientChangeMap_eq_bcL]; exact map_add _ _ _

theorem coefficientChangeMap_zero₂ : coefficientChangeMap₂ W0 f φR hφ 0 = 0 := by
  rw [coefficientChangeMap_eq_bcL]; exact map_zero _

theorem coefficientChangeMap_sum₂ {ι : Type} (s : Finset ι) (X : ι → MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (∑ i ∈ s, X i) = ∑ i ∈ s, coefficientChangeMap₂ W0 f φR hφ (X i) := by
  rw [coefficientChangeMap_eq_bcL]; exact map_sum _ _ _

theorem coefficientChangeMap_smul₂ (a : (chS f).range) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (a • X) = φR a • coefficientChangeMap₂ W0 f φR hφ X := by
  induction X using TensorProduct.induction_on with
  | zero => rw [smul_zero, coefficientChangeMap_zero₂, smul_zero]
  | tmul b v =>
    rw [TensorProduct.smul_tmul', coefficientChangeMap_tmul, coefficientChangeMap_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, coefficientChangeMap_add₂, hx, hy, coefficientChangeMap_add₂, smul_add]

theorem coefficientChangeMap_baseChange₂ (T : DescendedBasicLattice c W0 →ₗ[c.O] DescendedBasicLattice c W0) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (LinearMap.baseChange (chS f).range T X) = LinearMap.baseChange R T (coefficientChangeMap₂ W0 f φR hφ X) := by
  induction X using TensorProduct.induction_on with
  | zero => rw [map_zero, coefficientChangeMap_zero₂, map_zero]
  | tmul b v => rw [LinearMap.baseChange_tmul, coefficientChangeMap_tmul, coefficientChangeMap_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, coefficientChangeMap_add₂, hx, hy, coefficientChangeMap_add₂, map_add]

theorem coefficientChangeMap_scAct (r : Ql B.p) (g : PadicGeneralLinearProduct D) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (scAct D (DescendedBasicLattice c W0) (chS f).range r g X) = scAct D (DescendedBasicLattice c W0) R r g (coefficientChangeMap₂ W0 f φR hφ X) := by
  unfold scAct
  split_ifs with h
  · exact coefficientChangeMap_baseChange₂ W0 f φR hφ _ X
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coefficientChangeMap_zero₂]

theorem coefficientChangeMap_twAct {U : Type} (act : U → PadicGeneralLinearProduct D) (εA : U → ((chS f).range)ˣ) (εR : U → Rˣ)
    (hε : ∀ u, φR (εA u : (chS f).range) = (εR u : R)) (u : U) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (twAct (DescendedBasicLattice c W0) (chS f).range act εA u X) = twAct (DescendedBasicLattice c W0) R act εR u (coefficientChangeMap₂ W0 f φR hφ X) := by
  unfold twAct
  split_ifs with h
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, coefficientChangeMap_smul₂, coefficientChangeMap_baseChange₂, hε]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coefficientChangeMap_zero₂]

theorem linearMap_ext_coefficientChangeMap (F G : MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (h : ∀ X, F (coefficientChangeMap₂ W0 f φR hφ X) = G (coefficientChangeMap₂ W0 f φR hφ X)) : F = G := by
  apply LinearMap.ext
  intro Y
  induction Y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r v =>
    have e : r ⊗ₜ[c.O] v = r • coefficientChangeMap₂ W0 f φR hφ ((1 : (chS f).range) ⊗ₜ[c.O] v) := by
      rw [coefficientChangeMap_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem twRep_coefficientChangeMap {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (εA : U → ((chS f).range)ˣ) (εR : U → Rˣ)
    (hε : ∀ u, φR (εA u : (chS f).range) = (εR u : R))
    (hA : twAct (DescendedBasicLattice c W0) (chS f).range act εA 1 = 1 ∧ ∀ u v, twAct (DescendedBasicLattice c W0) (chS f).range act εA (u * v) =
      twAct (DescendedBasicLattice c W0) (chS f).range act εA u * twAct (DescendedBasicLattice c W0) (chS f).range act εA v) :
    (twAct (DescendedBasicLattice c W0) R act εR 1 = 1 ∧ ∀ u v, twAct (DescendedBasicLattice c W0) R act εR (u * v) =
      twAct (DescendedBasicLattice c W0) R act εR u * twAct (DescendedBasicLattice c W0) R act εR v) ∧
    ∀ u X, coefficientChangeMap₂ W0 f φR hφ (twRep (DescendedBasicLattice c W0) (chS f).range act εA u X) =
      twRep (DescendedBasicLattice c W0) R act εR u (coefficientChangeMap₂ W0 f φR hφ X) := by
  have hR : twAct (DescendedBasicLattice c W0) R act εR 1 = 1 ∧ ∀ u v, twAct (DescendedBasicLattice c W0) R act εR (u * v) =
      twAct (DescendedBasicLattice c W0) R act εR u * twAct (DescendedBasicLattice c W0) R act εR v := by
    refine ⟨linearMap_ext_coefficientChangeMap W0 f φR hφ _ _ fun X => ?_, fun u v => linearMap_ext_coefficientChangeMap W0 f φR hφ _ _ fun X => ?_⟩
    · rw [← coefficientChangeMap_twAct W0 f φR hφ act εA εR hε, hA.1]; rfl
    · rw [Module.End.mul_apply, ← coefficientChangeMap_twAct W0 f φR hφ act εA εR hε, ← coefficientChangeMap_twAct W0 f φR hφ act εA εR hε,
        ← coefficientChangeMap_twAct W0 f φR hφ act εA εR hε, hA.2, Module.End.mul_apply]
  refine ⟨hR, fun u X => ?_⟩
  unfold twRep
  rw [dif_pos hA, dif_pos hR]
  exact coefficientChangeMap_twAct W0 f φR hφ act εA εR hε u X

end bc
end ArtinGaloisProofs.ModelOperatorBaseChange
