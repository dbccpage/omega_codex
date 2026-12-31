import Gln.ForMathlib.Compatibility02.Lemmas

open Finset AddMonoidAlgebra

namespace RingSeminorm

variable {R M : Type*} [Ring R] [AddMonoid M] (ν : RingSeminorm R) (ω : M → ℝ)

noncomputable def weighted (nonneg : ∀ e, 0 ≤ ω e) (mul_le : ∀ e e', ω (e + e') ≤ ω e * ω e') :
    RingSeminorm (AddMonoidAlgebra R M) :=
  let μ : AddGroupSeminorm (AddMonoidAlgebra R M) :=
    { toFun a := a.coeff.sum fun e r ↦ ν r * ω e
      map_zero' := by simp
      neg' a := by simp [Finsupp.sum]
      add_le' a b := by
        classical
        rw [coeff_add, Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
          a.coeff.sum_of_support_subset (subset_union_left (s₂ := b.coeff.support)) _ (by simp),
          b.coeff.sum_of_support_subset (subset_union_right (s₁ := a.coeff.support)) _ (by simp),
          ← sum_add_distrib]
        gcongr with e
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (nonneg e) }
  have map_single (e r) : μ (single e r) = ν r * ω e :=
    Finsupp.sum_single_index (h := fun e r ↦ ν r * ω e) (by simp)
  have sum_le (s : Finset M) (f : M → AddMonoidAlgebra R M) : μ (∑ e ∈ s, f e) ≤ ∑ e ∈ s, μ (f e) :=
    le_sum_of_subadditive μ (map_zero μ).le (map_add_le_add μ) s f
  { μ with
    mul_le' a b :=
      calc μ (a * b)
        _ ≤ ∑ e ∈ a.coeff.support, ∑ e' ∈ b.coeff.support,
            ν (a.coeff e * b.coeff e') * ω (e + e') := by
          simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, ← map_single]
          exact (sum_le _ _).trans (sum_le_sum fun e _ ↦ sum_le _ _)
        _ ≤ ∑ e ∈ a.coeff.support, ∑ e' ∈ b.coeff.support,
            ν (a.coeff e) * ω e * (ν (b.coeff e') * ω e') := by
          refine sum_le_sum fun e _ ↦ sum_le_sum fun e' _ ↦ ?_
          rw [mul_mul_mul_comm]
          exact mul_le_mul (map_mul_le_mul ν _ _) (mul_le e e') (nonneg _) (by positivity)
        _ = μ a * μ b := (sum_mul_sum ..).symm }

theorem weighted_single (nonneg mul_le) (e : M) (r : R) :
    ν.weighted ω nonneg mul_le (single e r) = ν r * ω e :=
  Finsupp.sum_single_index (h := fun e r ↦ ν r * ω e) (by simp)

end RingSeminorm
