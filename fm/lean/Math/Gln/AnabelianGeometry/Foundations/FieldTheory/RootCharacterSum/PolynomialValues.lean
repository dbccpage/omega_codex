import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

theorem map_eval_eq_sum_of_subring {F E : Type} [Field F] [Field E] (f : F → E) (R : Subring F) (h0 : f 0 = 0)
    (h1 : f 1 = 1)
    (hadd : ∀ x ∈ R, ∀ y ∈ R, f (x + y) = f x + f y ∧ f (x * y) = f x * f y)
    (Q : Polynomial F) (hQ : ∀ i, Q.coeff i ∈ R) {t : F} (ht : t ∈ R) (M : ℕ)
    (hM : Q.natDegree < M) :
    f (Q.eval t) = ∑ i ∈ Finset.range M, f (Q.coeff i) * f t ^ i := by
  classical
  rw [Polynomial.eval_eq_sum_range' hM]
  have hpow : ∀ i : ℕ, f (t ^ i) = f t ^ i := by
    intro i
    induction i with
    | zero => simpa using h1
    | succ i ih => rw [pow_succ, (hadd _ (R.pow_mem ht i) _ ht).2, ih, pow_succ]
  have key : ∀ s : Finset ℕ, f (∑ i ∈ s, Q.coeff i * t ^ i) = ∑ i ∈ s, f (Q.coeff i) * f t ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        (hadd _ (R.mul_mem (hQ a) (R.pow_mem ht a)) _
          (R.sum_mem fun i _ => R.mul_mem (hQ i) (R.pow_mem ht i))).1, ih,
        (hadd _ (hQ a) _ (R.pow_mem ht a)).2, hpow]
  exact key _

theorem map_eval_of_fix_coeff {K : Type} [Field K] (σ : HE.GK K) (F : Polynomial (HE.Cl K))
    (hF : ∀ k, σ (F.coeff k) = F.coeff k) (α : HE.Cl K) : σ (F.eval α) = F.eval (σ α) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hF]

end G
end PadicSections

end
