import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.UltrametricCongruence
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.WordOperator
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace TeichmullerCongruence

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums WordOperatorPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p
local notation "kb" => AlgebraicClosure k

theorem norm_teichmuller_neg_one_add_one_lt_one (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om) : ‖om.om (-1) + 1‖ < 1 := by
  have h := hA 1 (-1)
  rw [add_neg_cancel, om.zero, teichmuller_one₂] at h
  have e : (0 : 𝕂) - 1 - om.om (-1) = -(om.om (-1) + 1) := by ring
  rwa [e, norm_neg] at h

theorem norm_teichmullerMap_sub_sub_lt_one (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om) (y γ : kb) :
    ‖(om.om y - om.om γ) - om.om (y - γ)‖ < 1 := by
  have h1 := hA y (-γ)
  rw [← sub_eq_add_neg] at h1
  have hg : om.om (-γ) = om.om (-1) * om.om γ := by rw [← om.mul, neg_one_mul]
  have e : (om.om y - om.om γ) - om.om (y - γ) =
      -(om.om (y - γ) - om.om y - om.om (-γ)) - (om.om (-1) + 1) * om.om γ := by rw [hg]; ring
  rw [e]
  refine lt_of_le_of_lt (ultrametric_norm_sub_le_max₁₅ _ _) (max_lt ?_ ?_)
  · rwa [norm_neg]
  · rw [norm_mul]
    calc ‖om.om (-1) + 1‖ * ‖om.om γ‖ ≤ ‖om.om (-1) + 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_teichmuller_le_one₄ om γ) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact norm_teichmuller_neg_one_add_one_lt_one om hA

theorem base (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om) [CharP k p] {r : ℕ} (hr : 1 ≤ r) {y γ : kb}
    (hy : y ^ (p ^ r) = y) (hγ : γ ^ (p ^ r) = γ) :
    ‖(om.om y - om.om γ) - om.om (y - γ)‖ ≤ ‖(p : 𝕂)‖ := by
  have hβ : ‖om.om y - om.om γ‖ ≤ 1 := (ultrametric_norm_sub_le_max₁₅ _ _).trans (max_le (norm_teichmuller_le_one₄ om y) (norm_teichmuller_le_one₄ om γ))
  refine upgrade (norm_teichmuller_le_one₄ om _) hβ hr ?_ ?_ (norm_teichmullerMap_sub_sub_lt_one om hA y γ)
  · rw [← teichmuller_pow, sub_pow_char_pow, hy, hγ]
  · have h := norm_add_pow_prime_pow_sub_le hβ (norm_teichmuller_le_one₄ om γ) r
    rw [sub_add_cancel, ← teichmuller_pow, hy, ← teichmuller_pow, hγ] at h
    have e : (om.om y - om.om γ) ^ p ^ r - (om.om y - om.om γ) =
        -(om.om y - (om.om y - om.om γ) ^ p ^ r - om.om γ) := by ring
    rwa [e, norm_neg]

theorem term (om : TeichmullerMapData k p) (hA : IsAdditiveModMaximalIdeal om) [CharP k p] {r : ℕ} (hr : 1 ≤ r) {y γ : kb}
    (hy : y ^ (p ^ r) = y) (hγ : γ ^ (p ^ r) = γ) (a b e s κ : ℕ) (hκ : κ ≤ s + 1) :
    ‖(om.om y ^ a * (om.om y - 1) ^ b * (om.om y - om.om γ) ^ e) ^ (p ^ s) -
        om.om (y ^ a * (y - 1) ^ b * (y - γ) ^ e) ^ (p ^ s)‖ ≤ ‖(p : 𝕂)‖ ^ κ := by
  have h1 : (1 : kb) ^ (p ^ r) = 1 := one_pow _
  have b1 := base om hA hr hy h1
  have bc := base om hA hr hy hγ
  rw [teichmuller_one₂] at b1
  have no := norm_teichmuller_le_one₄ om y
  have n1 : ‖om.om y - 1‖ ≤ 1 := (ultrametric_norm_sub_le_max₁₅ _ _).trans (max_le no (by rw [norm_one]))
  have nc : ‖om.om y - om.om γ‖ ≤ 1 := (ultrametric_norm_sub_le_max₁₅ _ _).trans (max_le no (norm_teichmuller_le_one₄ om γ))
  have hom : om.om (y ^ a * (y - 1) ^ b * (y - γ) ^ e) =
      om.om y ^ a * om.om (y - 1) ^ b * om.om (y - γ) ^ e := by
    rw [om.mul, om.mul, teichmuller_pow, teichmuller_pow, teichmuller_pow]
  rw [hom]
  have hB : ‖om.om y ^ a * (om.om y - 1) ^ b * (om.om y - om.om γ) ^ e -
      om.om y ^ a * om.om (y - 1) ^ b * om.om (y - γ) ^ e‖ ≤ ‖(p : 𝕂)‖ := by
    have hp1 : (0 : ℝ) ≤ ‖(p : 𝕂)‖ := norm_nonneg _
    refine mul_congr ?_ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_teichmuller_le_one₄ om _)) ?_
      ((pow_sub_le nc (norm_teichmuller_le_one₄ om _) e).trans bc)
    · rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) no) (by positivity)
        (pow_le_one₀ (norm_nonneg _) n1)
    · refine mul_congr (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) no)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_teichmuller_le_one₄ om _)) ?_
        ((pow_sub_le n1 (norm_teichmuller_le_one₄ om _) b).trans b1)
      rw [sub_self, norm_zero]; exact hp1
  have nA : ‖om.om y ^ a * (om.om y - 1) ^ b * (om.om y - om.om γ) ^ e‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) no) (by positivity)
      (pow_le_one₀ (norm_nonneg _) n1)) (by positivity) (pow_le_one₀ (norm_nonneg _) nc)
  have nB : ‖om.om y ^ a * om.om (y - 1) ^ b * om.om (y - γ) ^ e‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) no) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (norm_teichmuller_le_one₄ om _))) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (norm_teichmuller_le_one₄ om _))
  have h := norm_pow_prime_pow_sub_le₅ nA nB le_rfl (by rw [pow_one]; exact hB) s
  exact h.trans (pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt norm_p_lt) (by omega))

end TeichmullerCongruence
end Hzk
end G
end PadicSections
