import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.Digit
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoC
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]}

theorem teichmuller_add_sub_weightedDigitNorm_le_of_le (hB : D.IsTeichmullerThetaPair te θ) (u v : O) (huv : ‖sh (v : B)‖ ≤ ‖sh (u : B)‖) :
    ∃ K : D.A, te u + te v - te (u + v) = IntegralUniformiser D * K ∧ ∀ j, WeightedDigitNorm D te j K ≤ ‖sh (u : B)‖ := by
  obtain ⟨θ₀, hT⟩ := D.uf.2.1
  by_cases hu : (u : B) = 0
  · have hu' : u = 0 := Subtype.ext hu
    have hv0 : sh (v : B) = 0 := norm_le_zero_iff.1 (by simpa [hu] using huv)
    have hv' : v = 0 := Subtype.ext ((map_eq_zero sh).1 hv0)
    refine ⟨0, ?_, fun j => ?_⟩
    · subst hu' hv'; simp [teichmuller_zero_of_bt D te hB]
    · rw [weightedDigitNorm_zero D te hB]; exact norm_nonneg _
  · have hm : (v : B) / u ∈ O := by
      rw [hT.mem, map_div₀, norm_div]
      exact div_le_one_of_le₀ huv (norm_nonneg _)
    set w' : O := ⟨(v : B) / u, hm⟩ with hw'
    have ev : v = u * w' := Subtype.ext (by simp [hw']; field_simp)
    have euv : u + v = u * (1 + w') := by rw [ev]; ring
    set Y : D.A := 1 + te w' - te (1 + w') with hY
    have hpY : D.pr Y = 0 := by
      rw [hY, map_sub, map_add, map_one, (hB.1 _).1, (hB.1 _).1]; ring
    have hY2 := eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB Y
    rw [hpY, teichmuller_zero_of_bt D te hB, zero_add] at hY2
    refine ⟨te u * FirstDigitRemainder D te Y, ?_, fun j => ?_⟩
    · have e1 : te u + te v - te (u + v) = te u * Y := by
        rw [euv, ev, map_mul, map_mul, hY]; ring
      rw [e1]
      conv_lhs => rw [hY2]
      ring
    · rw [weightedDigitNorm_teichmuller_mul D te hB]
      exact mul_le_of_le_one_right (norm_nonneg _) (weightedDigitNorm_le_one D te j _)

theorem teichmuller_add_sub_weightedDigitNorm_le_max (hB : D.IsTeichmullerThetaPair te θ) (u v : O) :
    ∃ K : D.A, te u + te v - te (u + v) = IntegralUniformiser D * K ∧ ∀ j, WeightedDigitNorm D te j K ≤ max ‖sh (u : B)‖ ‖sh (v : B)‖ := by
  rcases le_total ‖sh (v : B)‖ ‖sh (u : B)‖ with h | h
  · obtain ⟨K, h1, h2⟩ := teichmuller_add_sub_weightedDigitNorm_le_of_le D te hB u v h
    exact ⟨K, h1, fun j => (h2 j).trans (le_max_left _ _)⟩
  · obtain ⟨K, h1, h2⟩ := teichmuller_add_sub_weightedDigitNorm_le_of_le D te hB v u h
    refine ⟨K, ?_, fun j => (h2 j).trans (le_max_right _ _)⟩
    rw [← h1, add_comm u v]; ring

theorem firstDigitRemainder_add_carry (hB : D.IsTeichmullerThetaPair te θ) (x y : D.A) : ∃ K : D.A,
    FirstDigitRemainder D te (x + y) = FirstDigitRemainder D te x + FirstDigitRemainder D te y + K ∧
    ∀ j, WeightedDigitNorm D te j K ≤ max (WeightedDigitNorm D te 0 x) (WeightedDigitNorm D te 0 y) := by
  obtain ⟨K, h1, h2⟩ := teichmuller_add_sub_weightedDigitNorm_le_max D te hB (D.pr x) (D.pr y)
  refine ⟨K, ?_, fun j => by rw [weightedDigitNorm_index_zero, weightedDigitNorm_index_zero]; exact h2 j⟩
  have sx := eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB x
  have sy := eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB y
  have sxy := eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB (x + y)
  rw [map_add D.pr] at sxy
  apply integralUniformiser_mul_left_cancel D
  linear_combination sx + sy - sxy + h1

def InitialDigitsBoundedBy (i : ℕ) (la : ℝ) (x : D.A) : Prop := ∀ j ≤ i, WeightedDigitNorm D te j x ≤ la

theorem initialDigitsBoundedBy_firstDigitRemainder {i : ℕ} {la : ℝ} {x : D.A} (h : InitialDigitsBoundedBy D te (i + 1) la x) :
    InitialDigitsBoundedBy D te i (la / ‖(ϖ : ℂ_[l])‖) (FirstDigitRemainder D te x) := by
  intro j hj
  have := h (j + 1) (by omega)
  rw [weightedDigitNorm_succ] at this
  rw [le_div_iff₀ (norm_uniformiser_pos D), mul_comm]; exact this

theorem initialDigitsBoundedBy_add (hB : D.IsTeichmullerThetaPair te θ) : ∀ (i : ℕ) (la : ℝ) (x y : D.A),
    InitialDigitsBoundedBy D te i la x → InitialDigitsBoundedBy D te i la y → InitialDigitsBoundedBy D te i la (x + y) := by
  intro i
  induction i with
  | zero =>
    intro la x y hx hy j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact (weightedDigitNorm_zero_add_le D te x y).trans (max_le (hx 0 le_rfl) (hy 0 le_rfl))
  | succ i ih =>
    intro la x y hx hy j hj
    have hla : 0 ≤ la := (weightedDigitNorm_nonneg D te 0 x).trans (hx 0 (Nat.zero_le _))
    have hw0 := norm_uniformiser_pos D
    have hw1 := norm_uniformiser_lt_one D
    rcases j with _ | j
    · exact (weightedDigitNorm_zero_add_le D te x y).trans (max_le (hx 0 (Nat.zero_le _)) (hy 0 (Nat.zero_le _)))
    · obtain ⟨K, hK, hKb⟩ := firstDigitRemainder_add_carry D te hB x y
      have hK' : InitialDigitsBoundedBy D te i (la / ‖(ϖ : ℂ_[l])‖) K := by
        intro j' _
        have h1 : la ≤ la / ‖(ϖ : ℂ_[l])‖ := by
          rw [le_div_iff₀ hw0]; nlinarith
        exact ((hKb j').trans (max_le (hx 0 (Nat.zero_le _)) (hy 0 (Nat.zero_le _)))).trans h1
      have h2 := ih _ _ _ (ih _ _ _ (initialDigitsBoundedBy_firstDigitRemainder D te hx) (initialDigitsBoundedBy_firstDigitRemainder D te hy)) hK' j (by omega)
      rw [weightedDigitNorm_succ, hK]
      calc ‖(ϖ : ℂ_[l])‖ * WeightedDigitNorm D te j (FirstDigitRemainder D te x + FirstDigitRemainder D te y + K)
          ≤ ‖(ϖ : ℂ_[l])‖ * (la / ‖(ϖ : ℂ_[l])‖) := by gcongr
        _ = la := by field_simp
end P1LoC
end PadicSections.G.LocalCurveModels
