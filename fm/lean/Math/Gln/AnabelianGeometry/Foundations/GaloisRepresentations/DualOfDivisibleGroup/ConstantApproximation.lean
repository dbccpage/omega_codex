import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.RestrictedValuation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_constant_approximation_ratFunc {F : Type} [Field F] [Fintype F] (t₀ : F)
    (w : ValuationSubring (HE.Cl (RatFunc F)))
    (hw : w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1) (f : RatFunc F)
    (hf : valuationRestrictRatFunc w f ≤ 1) : ∃ a : F, valuationRestrictRatFunc w (f - algebraMap F (RatFunc F) a) < 1 := by
  by_cases f0 : f = 0
  · exact ⟨0, by rw [f0, map_zero, sub_zero, map_zero]; exact zero_lt_one⟩
  have hu0 : valuationRestrictRatFunc w (algebraMap F[X] (RatFunc F) (X - C t₀)) < 1 := by
    rw [valuationRestrictRatFunc_X_sub_C]; exact hw
  obtain ⟨P1, hP, hP1⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.num (RatFunc.num_ne_zero f0) t₀
  obtain ⟨R1, hR, hR1⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.denom (RatFunc.denom_ne_zero f) t₀
  generalize f.num.rootMultiplicity t₀ = a at hP
  generalize f.denom.rootMultiplicity t₀ = b at hR
  have hP1e : P1.eval t₀ ≠ 0 := fun h => hP1 (dvd_iff_isRoot.mpr h)
  have hR1e : R1.eval t₀ ≠ 0 := fun h => hR1 (dvd_iff_isRoot.mpr h)
  have hVP := valuationRestrict_unit t₀ w hw P1 hP1e
  have hVR := valuationRestrict_unit t₀ w hw R1 hR1e
  have hratFuncNeZero : algebraMap F[X] (RatFunc F) R1 ≠ 0 := by
    intro h; rw [h, map_zero] at hVR; exact zero_ne_one hVR
  have hUne : algebraMap F[X] (RatFunc F) (X - C t₀) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (X_sub_C_ne_zero t₀)
  have hf_eq : f = (algebraMap F[X] (RatFunc F) (X - C t₀)) ^ a * algebraMap F[X] (RatFunc F) P1 /
      ((algebraMap F[X] (RatFunc F) (X - C t₀)) ^ b * algebraMap F[X] (RatFunc F) R1) := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [hP, hR, map_mul, map_mul, map_pow, map_pow]
  set U := algebraMap F[X] (RatFunc F) (X - C t₀) with hUdef
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
    rw [hk, pow_add, pow_add] at hf_eq
    have e : f * (algebraMap F[X] (RatFunc F) (X - C t₀)) ^ (k + 1) =
        algebraMap F[X] (RatFunc F) P1 / algebraMap F[X] (RatFunc F) R1 := by
      rw [hf_eq]; field_simp; ring
    have := congrArg (valuationRestrictRatFunc w) e
    rw [map_mul, map_pow, map_div₀, hVP, hVR, div_one] at this
    have hlt := lt_of_le_of_lt (mul_le_of_le_one_left' hf) (pow_lt_one₀ zero_le hu0 (Nat.succ_ne_zero k))
    rw [this] at hlt
    exact lt_irrefl _ hlt
  · subst hab
    refine ⟨P1.eval t₀ / R1.eval t₀, ?_⟩
    have e : f - algebraMap F (RatFunc F) (P1.eval t₀ / R1.eval t₀) =
        algebraMap F[X] (RatFunc F) (P1 * C (R1.eval t₀) - C (P1.eval t₀) * R1) /
          (algebraMap F[X] (RatFunc F) R1 * algebraMap F (RatFunc F) (R1.eval t₀)) := by
      have hc : algebraMap F (RatFunc F) (R1.eval t₀) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr hR1e
      rw [hf_eq, map_sub, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
        ← RatFunc.algebraMap_eq_C, map_div₀]
      field_simp
    rw [e, map_div₀, map_mul, hVR, valuationRestrictRatFunc_const_eq_one w _ hR1e, mul_one, div_one]
    have := valuationRestrict_evalLt t₀ w hw (P1 * C (R1.eval t₀) - C (P1.eval t₀) * R1)
    simpa [eval_sub, eval_mul, eval_C, mul_comm] using this
  · refine ⟨0, ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
    rw [hk, pow_add, pow_add] at hf_eq
    have e : f = (algebraMap F[X] (RatFunc F) (X - C t₀)) ^ (k + 1) *
        (algebraMap F[X] (RatFunc F) P1 / algebraMap F[X] (RatFunc F) R1) := by
      rw [hf_eq]; field_simp; ring
    rw [map_zero, sub_zero, e, map_mul, map_pow, map_div₀, hVP, hVR, div_one, mul_one]
    exact pow_lt_one₀ zero_le hu0 (Nat.succ_ne_zero k)

end G
end PadicSections
