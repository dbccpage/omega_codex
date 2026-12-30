import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.PsiOnSpan

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiLocalizedSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan FrobeniusIterateAeval LocalizedSubring PsiOnPowers PsiIterateUnitTerm
  PsiBaseSubring

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

variable {La : Finset X.A} {S : X.A}

theorem si_eq_pow_q_of_ch (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) : X.Dt.si S = S ^ X.q := by
  obtain ⟨s, -, rfl⟩ := s_ex hC; exact PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX s

theorem exists_pow_mul_psi_mem_localizedSpan (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) :
    ∃ C : ℕ, ∀ r ∈ LocalizedAwaySubring hC, X.EvalAtCoordinate X.D0 ^ C * ψ r ∈ LocalizedAwaySubring hC := by
  obtain ⟨C, hC0⟩ := psi_R0 hX hC
  obtain ⟨v, hv⟩ := (PsiIterateDenominator.y_unit hX).exists_right_inv
  refine ⟨C, fun r hr => ?_⟩
  obtain ⟨i, hi⟩ := hr
  have h1 : S ^ i * ψ r = ψ (S ^ (i * (X.q - 1)) * (S ^ i * r)) := by
    rw [← psi_frobenius_mul, map_pow, si_eq_pow_q_of_ch hX hC, ← mul_assoc, ← pow_mul, ← pow_add]
    congr 3
    have : 1 ≤ X.q := Nat.pos_of_ne_zero (NeZero.ne _)
    rw [mul_comm X.q i]
    zify [this]; ring
  have h2 : (X.Dt.y * X.EvalAtCoordinate X.D0) ^ C * ψ r ∈ LocalizedAwaySubring hC := by
    refine ⟨i, ?_⟩
    rw [mul_left_comm, h1]
    exact hC0 _ (mul_mem' hC (pow_mem' hC (S_mem hC) _) hi)
  have e : X.EvalAtCoordinate X.D0 ^ C * ψ r = v ^ C * ((X.Dt.y * X.EvalAtCoordinate X.D0) ^ C * ψ r) := by
    rw [mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_comm v, hv, one_pow, one_mul]
  rw [e]; exact (LocalizedAwaySubring hC).mul_mem ((LocalizedAwaySubring hC).pow_mem (y_inv_mem hC hv) C) h2

theorem a4_one (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (m : ℕ) :
    ∃ m' : ℕ, ∀ r ∈ LocalizedAwaySubring hC, ∃ r' ∈ LocalizedAwaySubring hC, ψ (X.EvalAtCoordinate X.D0 ^ m' * r) = X.EvalAtCoordinate X.D0 ^ m * r' := by
  obtain ⟨C, hC1⟩ := exists_pow_mul_psi_mem_localizedSpan hX hC
  obtain ⟨w, hw⟩ := PowerDivisibleByExpand.key2 hX X.D0 (m + C)
  refine ⟨X.q * (m + C + X.κ), fun r hr => ?_⟩
  have hs : X.Dt.si (X.EvalAtCoordinate X.D0) = aeval X.Dt.y (expand X.Wk X.q X.D0) := by
    have := frobenius_iterate_aeval_eq_aeval_expand hX 1 X.D0
    rw [pow_one, Function.iterate_one] at this
    rw [Dy_eq_aeval, this]
  have e : X.EvalAtCoordinate X.D0 ^ (X.q * (m + C + X.κ)) * r =
      X.Dt.si (X.EvalAtCoordinate X.D0 ^ (m + C)) * (aeval X.Dt.y w * r) := by
    rw [map_pow, hs, ← mul_assoc, ← map_pow, ← map_mul, ← hw, map_pow, ← Dy_eq_aeval]
  refine ⟨X.EvalAtCoordinate X.D0 ^ C * ψ (aeval X.Dt.y w * r),
    hC1 _ ((LocalizedAwaySubring hC).mul_mem (aeval_mem hC w) hr), ?_⟩
  rw [e, psi_frobenius_mul, pow_add, mul_assoc]

theorem a4 (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (n m : ℕ) :
    ∃ m' : ℕ, ∀ r ∈ LocalizedAwaySubring hC, ∃ r' ∈ LocalizedAwaySubring hC, ψ^[n] (X.EvalAtCoordinate X.D0 ^ m' * r) = X.EvalAtCoordinate X.D0 ^ m * r' := by
  induction n generalizing m with
  | zero => exact ⟨m, fun r hr => ⟨r, hr, rfl⟩⟩
  | succ n ih =>
    obtain ⟨m1, h1⟩ := ih m
    obtain ⟨m', h2⟩ := a4_one hX hC m1
    refine ⟨m', fun r hr => ?_⟩
    obtain ⟨r1, hr1, e1⟩ := h2 r hr
    obtain ⟨r', hr', e2⟩ := h1 r1 hr1
    exact ⟨r', hr', by rw [Function.iterate_succ_apply, e1, e2]⟩

end PsiLocalizedSubring
end Hzk
end G
end PadicSections
