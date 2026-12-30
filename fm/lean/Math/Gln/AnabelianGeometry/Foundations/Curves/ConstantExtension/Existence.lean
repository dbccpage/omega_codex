import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.TensorIsField
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.TensorMap

namespace PadicSections
namespace G
namespace ConstantBaseChange

open scoped TensorProduct

theorem constantBaseChangeExists_holds : ConstantBaseChangeExists := by
  intro k K _ _ _ _ hK n hn
  classical
  have := Fintype.ofFinite k
  let kb := AlgebraicClosure k
  have hT := ConstantTensorIsField.isField (c := k) (E₁ := K) hK.2.2
  letI fL : Field (kb ⊗[k] K) :=
    { (Algebra.TensorProduct.instCommRing : CommRing (kb ⊗[k] K)), hT.toField with }
  have hq : Nat.card k = Fintype.card k := Nat.card_eq_fintype_card
  let φe := (FiniteField.frobeniusAlgEquivOfAlgebraic k kb) ^ n
  have hφ : ∀ x : kb, φe x = x ^ (Fintype.card k ^ n) := fun x => by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  let φ : kb →+* kb := φe.toRingEquiv.toRingHom
  let φi : kb →+* kb := φe.symm.toRingEquiv.toRingHom
  let mul_mem_augmentation_filtration : k →+* k := RingHom.id k
  let idK : K →+* K := RingHom.id K
  have cφ : ∀ r, φ (algebraMap k kb r) = algebraMap k kb (mul_mem_augmentation_filtration r) := fun r => φe.commutes r
  have cφi : ∀ r, φi (algebraMap k kb r) = algebraMap k kb (mul_mem_augmentation_filtration r) := fun r => φe.symm.commutes r
  have cσ : ∀ r, idK (algebraMap k K r) = algebraMap k K (mul_mem_augmentation_filtration r) := fun _ => rfl
  let ψf := TensorFrobeniusTwist.twistedTensorMap mul_mem_augmentation_filtration φ idK cφ cσ
  let ψb := TensorFrobeniusTwist.twistedTensorMap mul_mem_augmentation_filtration φi idK cφi cσ
  have hl : ∀ z, ψb (ψf z) = z := TensorFrobeniusTwist.twistedTensorMap_leftInverse mul_mem_augmentation_filtration mul_mem_augmentation_filtration φ φi idK idK cφ cσ cφi cσ
    (fun x => φe.symm_apply_apply x) (fun _ => rfl)
  have hr : ∀ z, ψf (ψb z) = z := TensorFrobeniusTwist.twistedTensorMap_leftInverse mul_mem_augmentation_filtration mul_mem_augmentation_filtration φi φ idK idK cφi cσ cφ cσ
    (fun x => φe.apply_symm_apply x) (fun _ => rfl)
  let ψ : (kb ⊗[k] K) ≃+* (kb ⊗[k] K) :=
    { toFun := ψf, invFun := ψb, left_inv := hl, right_inv := hr,
      map_mul' := ψf.map_mul, map_add' := ψf.map_add }
  let incR : K →ₐ[k] kb ⊗[k] K := Algebra.TensorProduct.includeRight
  have hgen : Algebra.adjoin kb (Set.range incR) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact Subalgebra.zero_mem _
    | tmul x y =>
      have hxy : x ⊗ₜ[k] y = x • (1 ⊗ₜ[k] y : kb ⊗[k] K) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hxy]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := ⇑incR) y)) x
    | add z w hz hw => exact Subalgebra.add_mem _ hz hw
  have hT1 : ∀ x : kb, ψf (x ⊗ₜ 1) = φ x ⊗ₜ 1 := fun x => by
    rw [TensorFrobeniusTwist.twistedTensorMap_tmul, map_one]
  have hT2 : ∀ x : kb, ψb (x ⊗ₜ 1) = φi x ⊗ₜ 1 := fun x => by
    rw [TensorFrobeniusTwist.twistedTensorMap_tmul, map_one]
  refine ⟨kb ⊗[k] K, fL, Algebra.TensorProduct.leftAlgebra, incR.toRingHom,
    ⟨ψ, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨φ x, ?_⟩
    change ψf (algebraMap kb (kb ⊗[k] K) x) = algebraMap kb (kb ⊗[k] K) (φ x)
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact hT1 x
  · intro x
    refine ⟨φi x, ?_⟩
    change ψb (algebraMap kb (kb ⊗[k] K) x) = algebraMap kb (kb ⊗[k] K) (φi x)
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact hT2 x
  · intro a
    change (1 : kb) ⊗ₜ[k] (algebraMap k K a) = algebraMap kb (kb ⊗[k] K) (algebraMap k kb a)
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  · exact hgen
  · intro x
    change ψf (1 ⊗ₜ x) = 1 ⊗ₜ x
    rw [TensorFrobeniusTwist.twistedTensorMap_tmul, map_one]
    rfl
  · intro a
    change ψf (algebraMap kb (kb ⊗[k] K) a) = algebraMap kb (kb ⊗[k] K) a ^ (Nat.card k ^ n)
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hT1, Algebra.TensorProduct.tmul_pow, one_pow, hq]
    congr 1
    exact hφ a

end ConstantBaseChange
end G
end PadicSections
