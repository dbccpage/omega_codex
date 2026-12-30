import Mathlib

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicUnipotentModulus

variable {X : Type} [Group X] [MeasurableSpace X] [MeasurableMul₂ X] [MeasurableInv X]

theorem ind_one_mul (A : Set X) (H : X → ℝ≥0∞) (g : X) : A.indicator H g = A.indicator 1 g * H g := by
  by_cases h : g ∈ A <;> simp [h]

theorem key (μ ν : Measure X) [SFinite μ] [SFinite ν] (H : X → ℝ≥0∞) (hH : Measurable H)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ g, A.indicator H g * ν {z | z * g ∈ B} ∂μ =
      ∫⁻ z, ∫⁻ g, A.indicator H g * B.indicator 1 (z * g) ∂μ ∂ν := by
  have e : ∀ g, ν {z | z * g ∈ B} = ∫⁻ z, B.indicator 1 (z * g) ∂ν := by
    intro g
    have hm : MeasurableSet {z : X | z * g ∈ B} := (measurable_mul_const g) hB
    rw [← lintegral_indicator_one hm]
    rfl
  have hmeas : Measurable (Function.uncurry fun g z => A.indicator H g * B.indicator (1 : X → ℝ≥0∞) (z * g)) :=
    ((hH.indicator hA).comp measurable_fst).mul
      ((measurable_one.indicator hB).comp (measurable_snd.mul measurable_fst))
  calc ∫⁻ g, A.indicator H g * ν {z | z * g ∈ B} ∂μ
      = ∫⁻ g, ∫⁻ z, A.indicator H g * B.indicator 1 (z * g) ∂ν ∂μ := by
        congr 1; funext g
        rw [e g, lintegral_const_mul]
        exact (measurable_one.indicator hB).comp (measurable_mul_const g)
    _ = _ := lintegral_lintegral_swap hmeas.aemeasurable

theorem swap_id (μ ν : Measure X) [μ.IsMulLeftInvariant] [SFinite μ] [SFinite ν]
    (hinv : ν.map (·⁻¹) = ν) (P : X → Prop) (hP : ∀ᵐ z ∂ν, P z)
    (H : X → ℝ≥0∞) (hH : Measurable H) (hHi : ∀ z g, P z → H (z * g) = H g)
    (D1 D2 : Set X) (h1 : MeasurableSet D1) (h2 : MeasurableSet D2) :
    ∫⁻ g, D1.indicator H g * ν {z | z * g ∈ D2} ∂μ = ∫⁻ g, D2.indicator H g * ν {z | z * g ∈ D1} ∂μ := by
  rw [key μ ν H hH D1 D2 h1 h2, key μ ν H hH D2 D1 h2 h1]
  set F : X → ℝ≥0∞ := fun z => ∫⁻ g, D2.indicator H g * D1.indicator 1 (z * g) ∂μ with hF
  have hFm : Measurable F := by
    have : Measurable (Function.uncurry fun z g => D2.indicator H g * D1.indicator (1 : X → ℝ≥0∞) (z * g)) :=
      ((hH.indicator h2).comp measurable_snd).mul
        ((measurable_one.indicator h1).comp (measurable_fst.mul measurable_snd))
    exact this.lintegral_prod_right'
  have step : ∀ᵐ z ∂ν, ∫⁻ g, D1.indicator H g * D2.indicator 1 (z * g) ∂μ = F z⁻¹ := by
    filter_upwards [hP] with z hz
    rw [hF]
    dsimp only
    rw [← lintegral_mul_left_eq_self (fun g => D2.indicator H g * D1.indicator 1 (z⁻¹ * g)) z]
    congr 1; funext g
    simp only [inv_mul_cancel_left]
    rw [ind_one_mul D1 H g, ind_one_mul D2 H (z * g), hHi z g hz]
    ring
  rw [lintegral_congr_ae step]
  have : ∫⁻ z, F z⁻¹ ∂ν = ∫⁻ z, F z ∂(ν.map (·⁻¹)) := (lintegral_map hFm measurable_inv).symm
  rw [this, hinv]

end GeneralLinearForms.Proofs₂.AdelicUnipotentModulus
