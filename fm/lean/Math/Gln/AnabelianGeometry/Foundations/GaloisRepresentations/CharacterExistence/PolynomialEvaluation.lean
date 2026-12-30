import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace LinearPolyEvaluation

open HE Polynomial

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem good (L : Subfield D.Om) {be : D.Om} (hbe : be ∈ L) :
    GoodPoly D L (X - C be) := by
  refine ⟨X - C ⟨be, hbe⟩, monic_X_sub_C _, irreducible_X_sub_C _, separable_X_sub_C, ?_⟩
  simp

theorem cop (L : Subfield D.Om) {be : D.Om} (hbe : be ∈ L) (h0 : be ≠ 0) :
    ∃ B' : Polynomial L, (X : Polynomial D.Om) = B'.map L.subtype ∧
      ∀ P' : Polynomial L, X - C be = P'.map L.subtype → IsCoprime P' B' := by
  refine ⟨X, by simp, fun P' hP => ?_⟩
  have hP' : P' = X - C ⟨be, hbe⟩ := by
    apply Polynomial.map_injective L.subtype L.subtype_injective
    rw [← hP]; simp
  subst hP'
  have ha : (⟨be, hbe⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  refine ⟨-C (⟨be, hbe⟩ : L)⁻¹, C (⟨be, hbe⟩ : L)⁻¹, ?_⟩
  have : (C (⟨be, hbe⟩ : L)⁻¹ * C ⟨be, hbe⟩ : Polynomial L) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ ha, C_1]
  linear_combination this

theorem coeff_mem (S : Subring D.Om) {be : D.Om} (hbe : be ∈ S) (n : ℕ) :
    (X - C be : Polynomial D.Om).coeff n ∈ S ∧ (X : Polynomial D.Om).coeff n ∈ S := by
  have hX : (X : Polynomial D.Om).coeff n ∈ S := by
    rw [coeff_X]; split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  refine ⟨?_, hX⟩
  rw [coeff_sub]
  refine S.sub_mem hX ?_
  rw [coeff_C]; split_ifs
  · exact hbe
  · exact S.zero_mem

theorem eval_evPoly {i : ℕ} {u : ValuationSubring (Cl K)} (G : EvaluationClauseAt p D i u) (P : Polynomial D.Om)
    (x : Cl K) : (evPoly D i u P).eval x =
      ∑ k ∈ Finset.range (P.natDegree + 1), D.ev i u (P.coeff k) * x ^ k := by
  have h0 : D.ev i u 0 = 0 := evaluationClauseAt_ev_zero G
  unfold evPoly
  rw [eval_finsetSum]
  simp only [eval_monomial]
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_natDegree_of_mem_supp k hk
  · intro k _ hk
    rw [notMem_support_iff.mp hk, h0, zero_mul]

theorem eval_lin {i : ℕ} {u : ValuationSubring (Cl K)} (G : EvaluationClauseAt p D i u) {be : D.Om}
    (hbe : be ∈ D.R i) (x : Cl K) : (evPoly D i u (X - C be)).eval x = x - D.ev i u be := by
  rw [eval_evPoly G, natDegree_X_sub_C]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_sub, coeff_X_zero,
    coeff_X_one, coeff_C, pow_zero, pow_one, mul_one]
  simp only [one_ne_zero, if_false, sub_zero, if_pos trivial, zero_sub]
  rw [neg_eq_zero_sub, evaluationClauseAt_ev_sub G (D.R i).zero_mem hbe, evaluationClauseAt_ev_zero G, G.1]
  ring

theorem eval_X {i : ℕ} {u : ValuationSubring (Cl K)} (G : EvaluationClauseAt p D i u) (x : Cl K) :
    (evPoly D i u X).eval x = x := by
  rw [eval_evPoly G, natDegree_X]
  simp [Finset.sum_range_succ, evaluationClauseAt_ev_zero G, G.1]

end LinearPolyEvaluation
end G
end PadicSections
