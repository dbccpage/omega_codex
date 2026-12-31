import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TensorProductDomain

noncomputable section

open TensorProduct

set_option synthInstance.maxHeartbeats 200000

namespace PadicSections.G.TwoFoldTensorInjectivity

variable (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

abbrev A2 := F ⊗[k] F

instance instDomA2 : IsDomain (A2 k F) := PadicSections.G.isDomain_tensorProduct_of_isAlgClosed₂ k F F

abbrev K2 := FractionRing (A2 k F)

abbrev A3 := K2 k F ⊗[k] F

instance instDomA3 : IsDomain (A3 k F) := PadicSections.G.isDomain_tensorProduct_of_isAlgClosed₂ k (K2 k F) F

abbrev L3 := FractionRing (A3 k F)

def ι0 : F →ₐ[k] K2 k F :=
  (IsScalarTower.toAlgHom k (A2 k F) (K2 k F)).comp Algebra.TensorProduct.includeLeft

def ι1 : F →ₐ[k] K2 k F :=
  (IsScalarTower.toAlgHom k (A2 k F) (K2 k F)).comp Algebra.TensorProduct.includeRight

def ψ : K2 k F →ₐ[k] L3 k F :=
  (IsScalarTower.toAlgHom k (A3 k F) (L3 k F)).comp Algebra.TensorProduct.includeLeft

def g2 : F →ₐ[k] L3 k F :=
  (IsScalarTower.toAlgHom k (A3 k F) (L3 k F)).comp Algebra.TensorProduct.includeRight

theorem productMap_injective₂ : Function.Injective (Algebra.TensorProduct.productMap (ι0 k F) (ι1 k F)) := by
  have e : ∀ z, Algebra.TensorProduct.productMap (ι0 k F) (ι1 k F) z = algebraMap (A2 k F) (K2 k F) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      simp [ι0, ι1, ← map_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  intro z w h
  rw [e, e] at h
  exact IsFractionRing.injective (A2 k F) (K2 k F) h

theorem injψ2 : Function.Injective (Algebra.TensorProduct.productMap (ψ k F) (g2 k F)) := by
  have e : ∀ z, Algebra.TensorProduct.productMap (ψ k F) (g2 k F) z = algebraMap (A3 k F) (L3 k F) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      simp [ψ, g2, ← map_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  intro z w h
  rw [e, e] at h
  exact IsFractionRing.injective (A3 k F) (L3 k F) h

theorem inj_pair (ι : F →ₐ[k] K2 k F) :
    Function.Injective (Algebra.TensorProduct.productMap ((ψ k F).comp ι) (g2 k F)) := by
  have hι : Function.Injective ι := ι.toRingHom.injective
  have hr : Function.Injective (LinearMap.rTensor F ι.toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hι
  have e : ∀ z, Algebra.TensorProduct.productMap ((ψ k F).comp ι) (g2 k F) z =
      Algebra.TensorProduct.productMap (ψ k F) (g2 k F) (LinearMap.rTensor F ι.toLinearMap z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  intro z w h
  rw [e, e] at h
  exact hr (injψ2 k F h)

end PadicSections.G.TwoFoldTensorInjectivity
