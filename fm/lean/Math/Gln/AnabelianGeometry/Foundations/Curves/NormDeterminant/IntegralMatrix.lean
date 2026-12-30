import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

theorem aeval_mulVec_of_eigenvector {Ω : Type} [Field Ω] {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n Ω)
    (v : n → Ω) (l : Ω) (hv : A *ᵥ v = l • v) (p : Polynomial Ω) :
    (Polynomial.aeval A p) *ᵥ v = p.eval l • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial j a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec, mul_smul]
    congr 1
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem det_mem_valuationSubring_of_isIntegral {Ω : Type} [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) {n : Type} [Fintype n]
    [DecidableEq n] (A : Matrix n n Ω) (hA : IsIntegral O A) : A.det ∈ O := by
  obtain ⟨f, hfm, hf⟩ := hA
  rw [Matrix.det_eq_prod_roots_charpoly]
  refine multiset_prod_mem _ fun l hl => ?_
  have hroot : (Matrix.scalar n l - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).1 hl
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  have hAv : A *ᵥ v = l • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; simp [Matrix.scalar_apply]
  have h1 : Polynomial.aeval A (f.map (algebraMap O Ω)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hf
  have h2 := aeval_mulVec_of_eigenvector A v l hAv (f.map (algebraMap O Ω))
  rw [h1, Matrix.zero_mulVec] at h2
  have h3 : (f.map (algebraMap O Ω)).eval l = 0 := by
    by_contra h
    exact hv0 (smul_eq_zero.1 h2.symm |>.resolve_left h)
  have hint : IsIntegral O l := ⟨f, hfm, by rw [Polynomial.eval₂_eq_eval_map]; exact h3⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
