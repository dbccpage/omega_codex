import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Filter Topology Function IsLocalRing

namespace ArtinAllFieldsProofs.FlatBoundarySeparation

theorem mem_map_of_flat {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {ι : Type} [Finite ι]
    (A : Ideal R) (P : ι → Ideal R) (hA : ∀ i, A ≤ P i) (hP : ⨅ i, P i ≤ A) {b : S}
    (hb : ∀ i, b ∈ (P i).map (algebraMap R S)) : b ∈ A.map (algebraMap R S) := by
  classical
  have := Fintype.ofFinite ι
  let f : (R ⧸ A) →ₗ[R] (∀ i, R ⧸ P i) := LinearMap.pi fun i => Submodule.factor (hA i)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    refine hP (Ideal.mem_iInf.2 fun i => ?_)
    have := congrFun hx i
    simp only [f, LinearMap.pi_apply, Pi.zero_apply] at this
    rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S) f hf
  have htq : ∀ (J : Ideal R) (x : S), TensorProduct.tensorQuotEquivQuotSMul S J (x ⊗ₜ[R] (1 : R ⧸ J)) =
      Submodule.Quotient.mk x := by
    intro J x
    rw [← TensorProduct.tensorQuotEquivQuotSMul_symm_mk, LinearEquiv.apply_symm_apply]
  have hz : b ⊗ₜ[R] (1 : R ⧸ A) = 0 := by
    apply hinj
    rw [map_zero]
    apply (TensorProduct.piRight R R S fun i => R ⧸ P i).injective
    rw [map_zero, LinearMap.lTensor_tmul]
    funext i
    have h1 : (f 1) i = 1 := by simp [f]
    show b ⊗ₜ[R] (f 1 i) = 0
    rw [h1]
    apply (TensorProduct.tensorQuotEquivQuotSMul S (P i)).injective
    rw [htq, map_zero, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map]
    exact hb i
  have := congrArg (TensorProduct.tensorQuotEquivQuotSMul S A) hz
  rw [htq, map_zero, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at this
  exact this

end ArtinAllFieldsProofs.FlatBoundarySeparation
