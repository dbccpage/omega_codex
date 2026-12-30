import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.Shift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoB
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

def TeichmullerDigit (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (j : ℕ) (a : D.A) : O := D.pr ((FirstDigitRemainder D te)^[j] a)

def WeightedDigitNorm (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (j : ℕ) (a : D.A) : ℝ :=
  ‖(ϖ : ℂ_[l])‖ ^ j * ‖sh (TeichmullerDigit D te j a : B)‖

variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]}

theorem weightedDigitNorm_index_zero (a : D.A) : WeightedDigitNorm D te 0 a = ‖sh (D.pr a : B)‖ := by
  simp [WeightedDigitNorm, TeichmullerDigit]

theorem weightedDigitNorm_succ (j : ℕ) (a : D.A) : WeightedDigitNorm D te (j + 1) a = ‖(ϖ : ℂ_[l])‖ * WeightedDigitNorm D te j (FirstDigitRemainder D te a) := by
  simp only [WeightedDigitNorm, TeichmullerDigit, Function.iterate_succ_apply, pow_succ]; ring

theorem weightedDigitNorm_nonneg (j : ℕ) (a : D.A) : 0 ≤ WeightedDigitNorm D te j a :=
  mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

theorem weightedDigitNorm_le_uniformiser_pow (j : ℕ) (a : D.A) : WeightedDigitNorm D te j a ≤ ‖(ϖ : ℂ_[l])‖ ^ j :=
  mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (norm_sharp_coe_le_one D _)

theorem weightedDigitNorm_le_one (j : ℕ) (a : D.A) : WeightedDigitNorm D te j a ≤ 1 :=
  (weightedDigitNorm_le_uniformiser_pow D te j a).trans (pow_le_one₀ (norm_uniformiser_pos D).le (norm_uniformiser_lt_one D).le)

theorem weightedDigitNorm_zero_add_le (x y : D.A) : WeightedDigitNorm D te 0 (x + y) ≤ max (WeightedDigitNorm D te 0 x) (WeightedDigitNorm D te 0 y) := by
  rw [weightedDigitNorm_index_zero, weightedDigitNorm_index_zero, weightedDigitNorm_index_zero, map_add]
  exact norm_sharp_add_le_max₂ D _ _

theorem weightedDigitNorm_zero_mul (x y : D.A) : WeightedDigitNorm D te 0 (x * y) = WeightedDigitNorm D te 0 x * WeightedDigitNorm D te 0 y := by
  rw [weightedDigitNorm_index_zero, weightedDigitNorm_index_zero, weightedDigitNorm_index_zero, map_mul]
  push_cast
  rw [map_mul, norm_mul]

theorem weightedDigitNorm_zero_uniformiser_mul (z : D.A) : WeightedDigitNorm D te 0 (IntegralUniformiser D * z) = 0 := by
  rw [weightedDigitNorm_index_zero, map_mul, pr_integralUniformiser]; simp

theorem weightedDigitNorm_succ_uniformiser_mul (hB : D.IsTeichmullerThetaPair te θ) (j : ℕ) (z : D.A) :
    WeightedDigitNorm D te (j + 1) (IntegralUniformiser D * z) = ‖(ϖ : ℂ_[l])‖ * WeightedDigitNorm D te j z := by
  rw [weightedDigitNorm_succ, firstDigitRemainder_uniformiser_mul D te hB]

theorem weightedDigitNorm_teichmuller_mul (hB : D.IsTeichmullerThetaPair te θ) (u : O) : ∀ (j : ℕ) (z : D.A),
    WeightedDigitNorm D te j (te u * z) = ‖sh (u : B)‖ * WeightedDigitNorm D te j z := by
  intro j
  induction j with
  | zero =>
    intro z
    rw [weightedDigitNorm_index_zero, weightedDigitNorm_index_zero, map_mul, (hB.1 u).1]
    push_cast
    rw [map_mul, norm_mul]
  | succ j ih =>
    intro z
    rw [weightedDigitNorm_succ, weightedDigitNorm_succ, digitRemainder_teichmuller_mul D te hB, ih]; ring

theorem weightedDigitNorm_zero (hB : D.IsTeichmullerThetaPair te θ) (j : ℕ) : WeightedDigitNorm D te j 0 = 0 := by
  have : (FirstDigitRemainder D te)^[j] 0 = 0 := Function.iterate_fixed (firstDigitRemainder_zero D te hB) j
  simp [WeightedDigitNorm, TeichmullerDigit, this]
end P1LoB
end PadicSections.G.LocalCurveModels
