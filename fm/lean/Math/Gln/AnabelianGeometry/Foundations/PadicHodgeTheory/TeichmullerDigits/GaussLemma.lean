import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.LargestDigit
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoG
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]}

theorem firstMaxWeightedDigit_mul_succ (hB : D.IsTeichmullerThetaPair te θ) {x y : D.A} {i j : ℕ} {ρ σ : ℝ} (hx : IsFirstMaxWeightedDigit D te x (i + 1) ρ)
    (hy : ∀ j', WeightedDigitNorm D te j' y ≤ σ) (hσ : 0 < σ)
    (h : IsFirstMaxWeightedDigit D te (FirstDigitRemainder D te x * y) (i + j) (ρ / ‖(ϖ : ℂ_[l])‖ * σ)) :
    IsFirstMaxWeightedDigit D te (x * y) (i + 1 + j) (ρ * σ) := by
  have hw0 := norm_uniformiser_pos D
  have e : x * y = te (D.pr x) * y + IntegralUniformiser D * (FirstDigitRemainder D te x * y) := by
    conv_lhs => rw [eq_teichmuller_add_uniformiser_mul_digitRemainder D te hB x]
    ring
  have hs := isFirstMaxWeightedDigit_uniformiser_mul D te hB h
  have e2 : ‖(ϖ : ℂ_[l])‖ * (ρ / ‖(ϖ : ℂ_[l])‖ * σ) = ρ * σ := by field_simp
  rw [e2, show i + j + 1 = i + 1 + j by omega] at hs
  rw [e]
  refine isFirstMaxWeightedDigit_add_of_lt D te hB (la := WeightedDigitNorm D te 0 x * σ) (fun j' => ?_) ?_ hs
  · rw [weightedDigitNorm_teichmuller_mul D te hB, ← weightedDigitNorm_index_zero]
    exact mul_le_mul_of_nonneg_left (hy j') (weightedDigitNorm_nonneg D te 0 x)
  · exact mul_lt_mul_of_pos_right (isFirstMaxWeightedDigit_firstDigitRemainder D te hx).1 hσ

theorem firstMaxWeightedDigit_mul_zero_zero (hB : D.IsTeichmullerThetaPair te θ) {x y : D.A} {ρ σ : ℝ} (hx : IsFirstMaxWeightedDigit D te x 0 ρ) (hy : IsFirstMaxWeightedDigit D te y 0 σ) :
    IsFirstMaxWeightedDigit D te (x * y) 0 (ρ * σ) := by
  obtain ⟨hρ, -, hx2, hx3⟩ := hx
  obtain ⟨hσ, -, hy2, hy3⟩ := hy
  refine ⟨mul_pos hρ hσ, ⟨0, mul_pos hρ hσ, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, ?_, fun j => ?_⟩
  · rw [weightedDigitNorm_zero_mul, hx2, hy2]
  · exact initialDigitsBoundedBy_mul D te hB j ρ σ x y (fun j' _ => hx3 j') (fun j' _ => hy3 j') j le_rfl

theorem isFirstMaxWeightedDigit_mul_gauss (hB : D.IsTeichmullerThetaPair te θ) : ∀ (i j : ℕ) (x y : D.A) (ρ σ : ℝ),
    IsFirstMaxWeightedDigit D te x i ρ → IsFirstMaxWeightedDigit D te y j σ → IsFirstMaxWeightedDigit D te (x * y) (i + j) (ρ * σ) := by
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero => intro x y ρ σ hx hy; exact firstMaxWeightedDigit_mul_zero_zero D te hB hx hy
    | succ j ih =>
      intro x y ρ σ hx hy
      have hp := (isFirstMaxWeightedDigit_firstDigitRemainder D te hy).2
      have h1 := ih x (FirstDigitRemainder D te y) ρ (σ / ‖(ϖ : ℂ_[l])‖) hx hp
      have h2 : IsFirstMaxWeightedDigit D te (FirstDigitRemainder D te y * x) (j + 0) (σ / ‖(ϖ : ℂ_[l])‖ * ρ) := by
        rw [mul_comm (FirstDigitRemainder D te y) x, mul_comm (σ / ‖(ϖ : ℂ_[l])‖) ρ]; simpa using h1
      have h3 := firstMaxWeightedDigit_mul_succ D te hB hy hx.2.2.2 hx.1 h2
      rw [mul_comm x y, mul_comm ρ σ]; simpa using h3
  | succ i ih =>
    intro j x y ρ σ hx hy
    exact firstMaxWeightedDigit_mul_succ D te hB hx hy.2.2.2 hy.1 (ih j (FirstDigitRemainder D te x) y _ σ (isFirstMaxWeightedDigit_firstDigitRemainder D te hx).2 hy)

theorem isFirstMaxWeightedDigit_pow (hB : D.IsTeichmullerThetaPair te θ) {a : D.A} {i : ℕ} {ρ : ℝ} (ha : IsFirstMaxWeightedDigit D te a i ρ) :
    ∀ n : ℕ, IsFirstMaxWeightedDigit D te (a ^ n) (n * i) (ρ ^ n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨one_pos, ⟨0, one_pos, fun j hj => absurd hj (by simp at hj ⊢)⟩, ?_, fun j => ?_⟩
    · simp [weightedDigitNorm_index_zero]
    · rw [pow_zero, pow_zero]; exact weightedDigitNorm_le_one D te j _
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact isFirstMaxWeightedDigit_mul_gauss D te hB _ _ _ _ _ _ ih ha
end P1LoG
end PadicSections.G.LocalCurveModels
