import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.TorsionCriterion
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.CoefficientRingFinite

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace MonicDenominatorReduction

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule FrobeniusIterateAeval LocalizedSubring

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

theorem D0_monic (hX : X.IsFrobeniusLevelData) : X.D0.Monic := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hX; exact h

theorem red_R0 (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (K : ℕ) (hK : 1 ≤ K) (r : X.A) (hr : r ∈ R0 X La) :
    ∃ (w : Fin (K * (X.D0.natDegree + 1)) × La → X.Wk) (r' : X.A), r' ∈ R0 X La ∧
      r = (∑ x, w x • (X.Dt.y ^ (x.1 : ℕ) * (x.2 : X.A))) + (X.Dt.y * X.EvalAtCoordinate X.D0) ^ K * r' := by
  classical
  set L := K * (X.D0.natDegree + 1) with hL
  have hEm : ((Polynomial.X * X.D0) ^ K).Monic := ((monic_X).mul (D0_monic hX)).pow K
  have hEd : ((Polynomial.X * X.D0) ^ K).natDegree = L := by
    rw [((monic_X).mul (D0_monic hX)).natDegree_pow, (monic_X).natDegree_mul (D0_monic hX),
      natDegree_X, hL]; ring
  have hE1 : (Polynomial.X * X.D0) ^ K ≠ 1 := by
    intro h; have := congrArg natDegree h; rw [hEd, natDegree_one] at this
    have : 1 ≤ L := by
      rw [hL]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hEK : (X.Dt.y * X.EvalAtCoordinate X.D0) ^ K = aeval X.Dt.y ((Polynomial.X * X.D0) ^ K) := by
    rw [ThetaImageClearingDenominators.E_eq, map_pow]
  refine Submodule.span_induction (p := fun r _ => ∃ (w : Fin L × La → X.Wk) (r' : X.A),
      r' ∈ R0 X La ∧ r = (∑ x, w x • (X.Dt.y ^ (x.1 : ℕ) * (x.2 : X.A))) +
        (X.Dt.y * X.EvalAtCoordinate X.D0) ^ K * r') ?_ ?_ ?_ ?_ hr
  · rintro z ⟨j, l0, hl0, rfl⟩
    set rr := (Polynomial.X ^ j : Polynomial X.Wk) %ₘ ((Polynomial.X * X.D0) ^ K)
    set qq := (Polynomial.X ^ j : Polynomial X.Wk) /ₘ ((Polynomial.X * X.D0) ^ K)
    have hdiv := modByMonic_add_div (Polynomial.X ^ j : Polynomial X.Wk) ((Polynomial.X * X.D0) ^ K)
    have hrr : rr.natDegree < L := by
      rw [← hEd]; exact natDegree_modByMonic_lt _ hEm hE1
    refine ⟨fun x => if (x.2 : X.A) = l0 then rr.coeff x.1 else 0, aeval X.Dt.y qq * l0,
      mul_mem' hC (aeval_R0 hC qq) (Submodule.subset_span ⟨0, l0, hl0, by simp⟩), ?_⟩
    have hy : X.Dt.y ^ j = aeval X.Dt.y rr + (X.Dt.y * X.EvalAtCoordinate X.D0) ^ K * aeval X.Dt.y qq := by
      rw [hEK, ← map_mul, ← map_add, hdiv, map_pow, aeval_X]
    rw [hy, add_mul, mul_assoc, aeval_eq_sum_range' hrr, Finset.sum_mul]
    congr 1
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single ⟨l0, hl0⟩]
    · simp
    · intro l _ hl
      have : (l : X.A) ≠ l0 := fun h => hl (Subtype.ext h)
      simp [this]
    · simp
  · exact ⟨0, 0, zero_mem _, by simp⟩
  · rintro a b - - ⟨w, r', hr', rfl⟩ ⟨w', r'', hr'', rfl⟩
    refine ⟨w + w', r' + r'', add_mem hr' hr'', ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add]
    abel
  · rintro c a - ⟨w, r', hr', rfl⟩
    refine ⟨c • w, c • r', Submodule.smul_mem _ c hr', ?_⟩
    simp only [Pi.smul_apply, smul_add, Finset.smul_sum, smul_smul, mul_smul_comm, smul_eq_mul]

end MonicDenominatorReduction
end Hzk
end G
end PadicSections
