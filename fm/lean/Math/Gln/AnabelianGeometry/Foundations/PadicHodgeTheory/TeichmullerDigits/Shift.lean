import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.Reduction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.ThetaBounded
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoA
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem norm_uniformiser_pos (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : 0 < ‖(ϖ : ℂ_[l])‖ := by
  rw [norm_pos_iff]; exact_mod_cast D.uf.1.1

theorem norm_uniformiser_lt_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1

theorem norm_sharp_coe_le_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (b : O) : ‖sh (b : B)‖ ≤ 1 := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  exact (hT.mem b).1 b.2

theorem norm_sharp_add_le_max₂ (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a b : B) : ‖sh (a + b)‖ ≤ max ‖sh a‖ ‖sh b‖ := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  have key : ∀ x y : B, ‖sh y‖ ≤ ‖sh x‖ → ‖sh (x + y)‖ ≤ ‖sh x‖ := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx
      have h0 : sh y = 0 := norm_le_zero_iff.1 (by simpa using hxy)
      simp [h0]
    · have hm : y / x ∈ O := by
        rw [hT.mem, map_div₀, norm_div]
        exact div_le_one_of_le₀ hxy (norm_nonneg _)
      have h2 := (hT.mem _).1 (O.add_mem _ _ O.one_mem hm)
      have e : x + y = x * (1 + y / x) := by field_simp
      rw [e, map_mul, norm_mul]
      calc ‖sh x‖ * ‖sh (1 + y / x)‖ ≤ ‖sh x‖ * 1 := by gcongr
        _ = ‖sh x‖ := mul_one _
  rcases le_total ‖sh b‖ ‖sh a‖ with h | h
  · exact (key a b h).trans (le_max_left _ _)
  · rw [add_comm]; exact (key b a h).trans (le_max_right _ _)

def IntegralUniformiser (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : D.A := ⟨D.al ϖ, (D.cst ϖ D.uf.1.2.1.le).fst⟩

theorem pr_integralUniformiser (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : D.pr (IntegralUniformiser D) = 0 :=
  (D.str.2.1 _).2 ⟨1, D.A.one_mem, by simp [IntegralUniformiser]⟩

theorem norm_scalarMap_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (c : k.1) (y : R) : ‖D.al c * y‖ = ‖(c : ℂ_[l])‖ * ‖y‖ :=
  (D.nr y).1 c

theorem al_uniformiser_mul_left_cancel (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) {x y : R} (h : D.al ϖ * x = D.al ϖ * y) : x = y := by
  have e : ‖D.al ϖ * (x - y)‖ = 0 := by rw [mul_sub, h, sub_self, norm_zero]
  rw [norm_scalarMap_mul] at e
  have := (mul_eq_zero.1 e).resolve_left (norm_uniformiser_pos D).ne'
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem integralUniformiser_mul_left_cancel (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) {x y : D.A} (h : IntegralUniformiser D * x = IntegralUniformiser D * y) : x = y := by
  apply Subtype.ext
  apply al_uniformiser_mul_left_cancel D
  exact congrArg Subtype.val h

def FirstDigitRemainder (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (a : D.A) : D.A :=
  if h : ∃ b ∈ D.A, ((a - te (D.pr a) : D.A) : R) = D.al ϖ * b then
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else 0

theorem eq_teichmuller_add_uniformiser_mul_digitRemainder (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) (a : D.A) :
    a = te (D.pr a) + IntegralUniformiser D * FirstDigitRemainder D te a := by
  have hp : D.pr (a - te (D.pr a)) = 0 := by rw [map_sub, (hB.1 _).1, sub_self]
  have h := (D.str.2.1 _).1 hp
  unfold FirstDigitRemainder
  rw [dif_pos h]
  apply Subtype.ext
  have e : (a : R) - (te (D.pr a) : R) = D.al ϖ * Classical.choose h := (Classical.choose_spec h).2
  show (a : R) = (te (D.pr a) : R) + D.al ϖ * Classical.choose h
  linear_combination e

theorem teichmuller_zero_of_bt (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) : te 0 = 0 := by
  have hee : te 0 * te 0 = te 0 := by rw [← map_mul, mul_zero]
  have hee' : (te 0 : R) * (te 0 : R) = (te 0 : R) := congrArg Subtype.val hee
  obtain ⟨b, hb, hbe⟩ := (D.str.2.1 (te 0)).1 (hB.1 0).1
  have hb1 : ‖b‖ ≤ 1 := periodRing_norm_integral_le_one D ⟨b, hb⟩
  have e2 : (te 0 : R) = D.al ϖ * (b * (te 0 : R)) := by
    calc (te 0 : R) = (te 0 : R) * (te 0 : R) := hee'.symm
      _ = D.al ϖ * b * (te 0 : R) := by rw [← hbe]
      _ = D.al ϖ * (b * (te 0 : R)) := mul_assoc _ _ _
  have hn : ‖(te 0 : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ * ‖(te 0 : R)‖ := by
    calc ‖(te 0 : R)‖ = ‖D.al ϖ * (b * (te 0 : R))‖ := congrArg norm e2
      _ = ‖(ϖ : ℂ_[l])‖ * ‖b * (te 0 : R)‖ := norm_scalarMap_mul D _ _
      _ ≤ ‖(ϖ : ℂ_[l])‖ * (‖b‖ * ‖(te 0 : R)‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖(ϖ : ℂ_[l])‖ * (1 * ‖(te 0 : R)‖) := by gcongr
      _ = ‖(ϖ : ℂ_[l])‖ * ‖(te 0 : R)‖ := by ring
  have hw1 := norm_uniformiser_lt_one D
  have h0 : ‖(te 0 : R)‖ ≤ 0 := by nlinarith [norm_nonneg ((te 0 : D.A) : R)]
  exact Subtype.ext (norm_le_zero_iff.1 h0)

theorem firstDigitRemainder_uniformiser_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) (z : D.A) :
    FirstDigitRemainder D te (IntegralUniformiser D * z) = z := by
  have h := eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB (IntegralUniformiser D * z)
  rw [map_mul D.pr, pr_integralUniformiser, zero_mul, teichmuller_zero_of_bt D te hB, zero_add] at h
  exact (integralUniformiser_mul_left_cancel D h).symm

theorem firstDigitRemainder_zero (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) :
    FirstDigitRemainder D te 0 = 0 := by
  have := firstDigitRemainder_uniformiser_mul D te hB 0
  rwa [mul_zero] at this

theorem digitRemainder_teichmuller_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]} (hB : D.IsTeichmullerThetaPair te θ) (u : O) (z : D.A) :
    FirstDigitRemainder D te (te u * z) = te u * FirstDigitRemainder D te z := by
  have h1 := eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB (te u * z)
  have h2 := eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB z
  rw [map_mul D.pr, (hB.1 u).1, map_mul te] at h1
  have h4 : te u * z = te u * te (D.pr z) + IntegralUniformiser D * (te u * FirstDigitRemainder D te z) := by
    conv_lhs => rw [h2]
    ring
  apply integralUniformiser_mul_left_cancel D
  linear_combination h4 - h1
end P1LoA
end PadicSections.G.LocalCurveModels
