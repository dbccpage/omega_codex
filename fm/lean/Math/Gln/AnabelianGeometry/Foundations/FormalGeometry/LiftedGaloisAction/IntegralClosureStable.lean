import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements

noncomputable section

namespace PadicSections
namespace G
namespace ActExC

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {k K : Type} [Field k] [Field K] [Algebra k K] {y : K}

theorem fix_adj (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (s : K)
    (hs : s ∈ Algebra.adjoin k {y}) : de s = s := by
  have h2 : s ∈ IntermediateField.adjoin k {y} :=
    IntermediateField.algebra_adjoin_le_adjoin k {y} hs
  exact de.commutes ⟨s, h2⟩

theorem fix_E (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (Fs : Finset k) :
    de (LinearFactorProduct₃ y Fs) = LinearFactorProduct₃ y Fs := by
  apply fix_adj de
  unfold LinearFactorProduct₃
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.prod_mem _ fun a _ => ?_)
  exact Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ a)

theorem fix_k (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (a : k) :
    de (algebraMap k K a) = algebraMap k K a :=
  fix_adj de _ (Subalgebra.algebraMap_mem _ a)

theorem fix_y (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) : de y = y :=
  fix_adj de _ (Algebra.subset_adjoin rfl)

theorem algEquiv_eval_map_aeval (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (Q : Polynomial (Polynomial k))
    (x : K) : de ((Q.map (aeval y).toRingHom).eval x) = (Q.map (aeval y).toRingHom).eval (de x) := by
  rw [eval_map, eval_map]
  have h := Polynomial.hom_eval₂ Q (aeval (R := k) y).toRingHom (de : K →+* K) x
  have e : (de : K →+* K).comp (aeval (R := k) y).toRingHom = (aeval (R := k) y).toRingHom := by
    ext c
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact fix_adj de _ (by simpa using Subalgebra.algebraMap_mem (Algebra.adjoin k {y}) c)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      exact fix_y de
  rw [e] at h
  exact h

theorem algEquiv_mem_integralClosure_adjoin (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (o : K)
    (ho : o ∈ integralClosure (Algebra.adjoin k {y}) K) :
    de o ∈ integralClosure (Algebra.adjoin k {y}) K := by
  let f : K →ₐ[Algebra.adjoin k {y}] K :=
    { (de : K →+* K) with commutes' := fun s => fix_adj de _ s.2 }
  exact IsIntegral.map f ho

theorem algEquiv_mem_integralClosure_div_pow (Fs : Finset k) (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) (z : K)
    (hz : z ∈ {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ,
      z = (o : K) / LinearFactorProduct₃ y Fs ^ m}) :
    de z ∈ {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ,
      z = (o : K) / LinearFactorProduct₃ y Fs ^ m} := by
  obtain ⟨o, ho, m, rfl⟩ := hz
  exact ⟨de o, algEquiv_mem_integralClosure_adjoin de o ho, m, by rw [map_div₀, map_pow, fix_E]⟩

end ActExC
end G
end PadicSections
