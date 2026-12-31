import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

universe u

namespace PadicSections
namespace V

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

theorem table_eval_eq_sum_monomials {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (p : ℕ × Fin (t.m + 1) →₀ L) :
    MulTableEval (algebraMap L FL) t.x t.om p = p.sum fun a r => r • (t.x ^ a.1 * t.om a.2) := by
  simp only [MulTableEval, Algebra.smul_def]

theorem mem_span_monomial_iff_exists_mulTableEval {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (f : FL) : f ∈ Submodule.span L (Set.range fun a : ℕ × Fin (t.m + 1) => t.x ^ a.1 * t.om a.2) ↔
      ∃ p, MulTableEval (algebraMap L FL) t.x t.om p = f := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  simp only [table_eval_eq_sum_monomials]

theorem mul_mem_span_range_of_mem_span {S E : Type*} [CommRing S] [CommRing E] [Algebra S E] {ι : Type*}
    (om : ι → E) (hmul : ∀ i j, om i * om j ∈ Submodule.span S (Set.range om)) {a b : E}
    (ha : a ∈ Submodule.span S (Set.range om)) (hb : b ∈ Submodule.span S (Set.range om)) :
    a * b ∈ Submodule.span S (Set.range om) := by
  have : Submodule.span S (Set.range om) * Submodule.span S (Set.range om) ≤
      Submodule.span S (Set.range om) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hmul i j
  exact this (Submodule.mul_mem_mul ha hb)

theorem isIntegral_of_mul_mem_span_range {S E : Type*} [CommRing S] [CommRing E] [Algebra S E] {ι : Type*}
    [Finite ι] (om : ι → E) (h1 : ∃ i, om i = 1)
    (hmul : ∀ i j, om i * om j ∈ Submodule.span S (Set.range om)) (i : ι) : IsIntegral S (om i) := by
  let T : Subalgebra S E := Submodule.toSubalgebra (Submodule.span S (Set.range om))
    (by obtain ⟨i, hi⟩ := h1; exact hi ▸ Submodule.subset_span ⟨i, rfl⟩)
    (fun a b ha hb => mul_mem_span_range_of_mem_span om hmul ha hb)
  refine IsIntegral.of_mem_of_fg T ?_ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Submodule.toSubalgebra_toSubmodule]
  exact Submodule.fg_span (Set.finite_range om)

theorem eval_mem_adjoin_table_x {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (p : Polynomial L) : p.eval₂ (algebraMap L FL) t.x ∈ Algebra.adjoin L {t.x} := by
  rw [← Polynomial.aeval_def]
  exact Polynomial.aeval_mem_adjoin_singleton L t.x

theorem integralClosureTable_mul_mem_span {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (i j : Fin (t.m + 1)) :
    t.om i * t.om j ∈ Submodule.span (Algebra.adjoin L {t.x}) (Set.range t.om) := by
  rw [t.rel.2 i j]
  refine Submodule.sum_mem _ fun k _ => ?_
  exact Submodule.smul_mem _ (⟨_, eval_mem_adjoin_table_x t (t.c i j k)⟩ : Algebra.adjoin L {t.x})
    (Submodule.subset_span ⟨k, rfl⟩)

theorem integralClosureTable_isIntegral {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL)
    (i : Fin (t.m + 1)) : IsIntegral (Algebra.adjoin L {t.x}) (t.om i) :=
  isIntegral_of_mul_mem_span_range t.om ⟨0, t.rel.1⟩ (integralClosureTable_mul_mem_span t) i

end V
end PadicSections
