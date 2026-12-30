import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.IntegralBasis

noncomputable section

universe u

namespace PadicSections
namespace V

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

theorem integralClosureTable_span_eq_top {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL) :
    Submodule.span (IntermediateField.adjoin L {t.x}) (Set.range t.om) = ⊤ := by
  set K := IntermediateField.adjoin L {t.x} with hK
  have hint : ∀ i, IsIntegral K (t.om i) := fun i => (integralClosureTable_isIntegral t i).tower_top
  have hadj : IntermediateField.adjoin K (Set.range t.om) = ⊤ := by
    have h := IntermediateField.adjoin_adjoin_left L {t.x} (Set.range t.om)
    rw [Set.singleton_union, t.gen] at h
    exact IntermediateField.restrictScalars_injective L
      (h.trans IntermediateField.restrictScalars_top.symm)
  have hmulK : ∀ i j, t.om i * t.om j ∈ Submodule.span K (Set.range t.om) := by
    intro i j
    rw [t.rel.2 i j]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Submodule.smul_mem _ (⟨_, IntermediateField.algebra_adjoin_le_adjoin L {t.x}
      (eval_mem_adjoin_table_x t (t.c i j k))⟩ : K) (Submodule.subset_span ⟨k, rfl⟩)
  rw [eq_top_iff]
  intro f hf0
  clear hf0
  have hf : f ∈ (IntermediateField.adjoin K (Set.range t.om)).toSubalgebra := by
    rw [hadj, IntermediateField.top_toSubalgebra]; exact Algebra.mem_top
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun y hy => by obtain ⟨i, rfl⟩ := hy; exact (hint i).isAlgebraic)] at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← t.rel.1]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul a b _ _ ha hb => exact mul_mem_span_range_of_mem_span t.om hmulK ha hb

theorem integralClosureTable_linearIndependent_algebraAdjoin {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL) :
    LinearIndependent (Algebra.adjoin L {t.x}) t.om := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hp : ∀ i, ∃ p : Polynomial L, aeval t.x p = (g i : FL) := fun i => by
    have : (g i : FL) ∈ (aeval t.x : Polynomial L →ₐ[L] FL).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (g i).2
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose p hp using hp
  let N := (Finset.univ.sup fun i => (p i).natDegree) + 1
  have hN : ∀ i, (p i).natDegree < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))
  have hsum : ∑ q ∈ Finset.range N ×ˢ (Finset.univ : Finset (Fin (t.m + 1))),
      (p q.2).coeff q.1 • (t.x ^ q.1 * t.om q.2) = 0 := by
    rw [Finset.sum_product_right]
    have h1 : ∀ i, ∑ a ∈ Finset.range N, (p i).coeff a • (t.x ^ a * t.om i) = (g i : FL) * t.om i := by
      intro i
      rw [← hp i, aeval_eq_sum_range' (hN i), Finset.sum_mul]
      simp only [smul_mul_assoc]
    simp only [h1]
    simpa [Subalgebra.smul_def] using hg
  have h0 := linearIndependent_iff'.1 t.indep _ _ hsum
  apply Subtype.ext
  show (g i : FL) = 0
  have hpi : p i = 0 := by
    ext a
    rw [coeff_zero]
    by_cases ha : a < N
    · exact h0 (a, i) (Finset.mem_product.2 ⟨Finset.mem_range.2 ha, Finset.mem_univ i⟩)
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN i) (not_lt.1 ha))
  rw [← hp i, hpi, map_zero]

theorem integralClosureTable_linearIndependent_fieldAdjoin {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL) :
    LinearIndependent (IntermediateField.adjoin L {t.x}) t.om :=
  (LinearIndependent.iff_fractionRing (Algebra.adjoin L {t.x}) (IntermediateField.adjoin L {t.x})).1
    (integralClosureTable_linearIndependent_algebraAdjoin t)

def TableRatFuncBasis {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (t : IntegralClosureTable L FL) :
    Module.Basis (Fin (t.m + 1)) (IntermediateField.adjoin L {t.x}) FL :=
  Module.Basis.mk (integralClosureTable_linearIndependent_fieldAdjoin t) (integralClosureTable_span_eq_top t).ge

theorem tableRatFuncBasis_apply {L FL : Type u} [Field L] [Field FL] [Algebra L FL]
    (t : IntegralClosureTable L FL) (i : Fin (t.m + 1)) : TableRatFuncBasis t i = t.om i :=
  Module.Basis.mk_apply _ _ _

end V
end PadicSections
