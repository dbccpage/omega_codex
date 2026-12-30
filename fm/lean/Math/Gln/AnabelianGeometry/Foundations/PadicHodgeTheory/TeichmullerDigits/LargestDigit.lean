import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerDigits.DigitIdeal
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1LoF
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) {θ : R →+* ℂ_[l]}

def IsFirstMaxWeightedDigit (x : D.A) (i : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∃ la < ρ, ∀ j < i, WeightedDigitNorm D te j x ≤ la) ∧ WeightedDigitNorm D te i x = ρ ∧ ∀ j, WeightedDigitNorm D te j x ≤ ρ

theorem isFirstMaxWeightedDigit_add_of_lt (hB : D.IsTeichmullerThetaPair te θ) {u v : D.A} {i : ℕ} {la ρ : ℝ} (hu : ∀ j, WeightedDigitNorm D te j u ≤ la)
    (hla : la < ρ) (hv : IsFirstMaxWeightedDigit D te v i ρ) : IsFirstMaxWeightedDigit D te (u + v) i ρ := by
  obtain ⟨hρ, ⟨lv, hlv, hv1⟩, hv2, hv3⟩ := hv
  have hlow : ∀ j < i, WeightedDigitNorm D te j (u + v) ≤ max la lv := fun j hj =>
    initialDigitsBoundedBy_add D te hB j (max la lv) u v (fun j' _ => (hu j').trans (le_max_left _ _))
      (fun j' hj' => (hv1 j' (by omega)).trans (le_max_right _ _)) j le_rfl
  have hall : ∀ j, WeightedDigitNorm D te j (u + v) ≤ ρ := fun j =>
    initialDigitsBoundedBy_add D te hB j ρ u v (fun j' _ => (hu j').trans hla.le) (fun j' _ => hv3 j') j le_rfl
  refine ⟨hρ, ⟨max la lv, max_lt hla hlv, hlow⟩, le_antisymm (hall i) ?_, hall⟩
  by_contra hc
  rw [not_le] at hc
  set m := max (max la lv) (WeightedDigitNorm D te i (u + v)) with hm
  have hmρ : m < ρ := max_lt (max_lt hla hlv) hc
  have s1 : InitialDigitsBoundedBy D te i m (u + v) := by
    intro j hj
    rcases Nat.lt_or_ge j i with h | h
    · exact (hlow j h).trans (le_max_left _ _)
    · have : j = i := by omega
      subst this; exact le_max_right _ _
  have s2 : InitialDigitsBoundedBy D te i m (-u) :=
    initialDigitsBoundedBy_neg D te hB (fun j _ => (hu j).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have s3 := initialDigitsBoundedBy_add D te hB i m _ _ s1 s2 i le_rfl
  have e : u + v + -u = v := by abel
  rw [e, hv2] at s3
  linarith

theorem isFirstMaxWeightedDigit_uniformiser_mul (hB : D.IsTeichmullerThetaPair te θ) {z : D.A} {i : ℕ} {ρ : ℝ} (h : IsFirstMaxWeightedDigit D te z i ρ) :
    IsFirstMaxWeightedDigit D te (IntegralUniformiser D * z) (i + 1) (‖(ϖ : ℂ_[l])‖ * ρ) := by
  obtain ⟨hρ, ⟨lz, hlz, h1⟩, h2, h3⟩ := h
  have hw0 := norm_uniformiser_pos D
  refine ⟨mul_pos hw0 hρ, ⟨‖(ϖ : ℂ_[l])‖ * max lz 0, mul_lt_mul_of_pos_left (max_lt hlz hρ) hw0, ?_⟩, ?_, ?_⟩
  · intro j hj
    rcases j with _ | j
    · rw [weightedDigitNorm_zero_uniformiser_mul]; positivity
    · rw [weightedDigitNorm_succ_uniformiser_mul D te hB]; gcongr; exact (h1 j (by omega)).trans (le_max_left _ _)
  · rw [weightedDigitNorm_succ_uniformiser_mul D te hB, h2]
  · intro j
    rcases j with _ | j
    · rw [weightedDigitNorm_zero_uniformiser_mul]; positivity
    · rw [weightedDigitNorm_succ_uniformiser_mul D te hB]; gcongr; exact h3 j

theorem isFirstMaxWeightedDigit_firstDigitRemainder {x : D.A} {i : ℕ} {ρ : ℝ} (h : IsFirstMaxWeightedDigit D te x (i + 1) ρ) :
    WeightedDigitNorm D te 0 x < ρ ∧ IsFirstMaxWeightedDigit D te (FirstDigitRemainder D te x) i (ρ / ‖(ϖ : ℂ_[l])‖) := by
  obtain ⟨hρ, ⟨lx, hlx, h1⟩, h2, h3⟩ := h
  have hw0 := norm_uniformiser_pos D
  refine ⟨(h1 0 (by omega)).trans_lt hlx, div_pos hρ hw0, ⟨lx / ‖(ϖ : ℂ_[l])‖, div_lt_div_of_pos_right hlx hw0, ?_⟩, ?_, ?_⟩
  · intro j hj
    have := h1 (j + 1) (by omega)
    rw [weightedDigitNorm_succ] at this
    rw [le_div_iff₀ hw0, mul_comm]; exact this
  · rw [weightedDigitNorm_succ] at h2
    rw [eq_div_iff hw0.ne', mul_comm]; exact h2
  · intro j
    have := h3 (j + 1)
    rw [weightedDigitNorm_succ] at this
    rw [le_div_iff₀ hw0, mul_comm]; exact this
end P1LoF
end PadicSections.G.LocalCurveModels
