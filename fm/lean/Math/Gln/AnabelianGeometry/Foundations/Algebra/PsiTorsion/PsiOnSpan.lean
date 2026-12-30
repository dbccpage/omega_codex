import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.LocalizedSpan
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.PowerDivisibleByExpand

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiBaseSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan FrobeniusIterateAeval LocalizedSubring PsiOnPowers PsiIterateUnitTerm

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem unif {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop) (hmono : ∀ i C, P i C → P i (C + 1))
    (h : ∀ i ∈ s, ∃ C, P i C) : ∃ C, ∀ i ∈ s, P i C := by
  classical
  have hm : ∀ i C C', C ≤ C' → P i C → P i C' := by
    intro i C C' hCC' hP
    induction C', hCC' using Nat.le_induction with
    | base => exact hP
    | succ n _ ih => exact hmono i n ih
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨C1, h1⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨C2, h2⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max C1 C2, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hm _ _ _ (le_max_right _ _) h2
    · exact hm _ _ _ (le_max_left _ _) (h1 i hi)

variable {La : Finset X.A} {S : X.A}

theorem psi_smul (hX : X.IsFrobeniusLevelData) (c : X.Wk) (a : X.A) : ψ (c • a) = c • ψ a :=
  psi_iterate_smul hX 1 c a

theorem E_R0 (hC : IsIntegralLiftChoice X La S) : X.Dt.y * X.EvalAtCoordinate X.D0 ∈ R0 X La := by
  rw [ThetaImageClearingDenominators.E_eq]; exact aeval_R0 hC _

theorem psi_R0 (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) :
    ∃ C : ℕ, ∀ r ∈ R0 X La, (X.Dt.y * X.EvalAtCoordinate X.D0) ^ C * ψ r ∈ R0 X La := by
  obtain ⟨C, hC0⟩ := unif (La ×ˢ Finset.range X.q)
    (fun x C => (X.Dt.y * X.EvalAtCoordinate X.D0) ^ C * ψ (X.Dt.y ^ x.2 * x.1) ∈ R0 X La)
    (fun x C h => by rw [pow_succ', mul_assoc]; exact mul_mem' hC (E_R0 hC) h)
    (fun x _ => ThetaImageClearingDenominators.exists_pow_mul_mem_of_clearing_denominators hC _)
  refine ⟨C, fun r hr => ?_⟩
  refine Submodule.span_induction
    (p := fun r _ => (X.Dt.y * X.EvalAtCoordinate X.D0) ^ C * ψ r ∈ R0 X La) ?_ ?_ ?_ ?_ hr
  · rintro z ⟨j, l, hl, rfl⟩
    have e : X.Dt.y ^ j * l = X.Dt.si (X.Dt.y ^ (j / X.q)) * (X.Dt.y ^ (j % X.q) * l) := by
      rw [map_pow, PAdicIdealPowers.si_y_eq_y_pow_q hX, ← pow_mul, ← mul_assoc, ← pow_add, Nat.div_add_mod]
    rw [e, psi_frobenius_mul, mul_left_comm]
    refine mul_mem' hC (pow_mem' hC (y_mem hC) _) ?_
    exact hC0 (l, j % X.q) (Finset.mem_product.2 ⟨hl, Finset.mem_range.2 (Nat.mod_lt _
      (Nat.pos_of_ne_zero (NeZero.ne _)))⟩)
  · rw [psi_zero, mul_zero]; exact zero_mem _
  · intro a b _ _ ha hb; rw [psi_add, mul_add]; exact add_mem ha hb
  · intro c a _ ha; rw [psi_smul hX, mul_smul_comm]; exact Submodule.smul_mem _ c ha

end PsiBaseSubring
end Hzk
end G
end PadicSections
