import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)

theorem op (R : ℝ) : IsOpen {z : ℂ | |z.re| < R} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
theorem cl (R : ℝ) : IsClosed {z : ℂ | |z.re| ≤ R} := isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const

theorem strip (hint : JacquetFunctionals.St_hint) {X : Type} [MeasurableSpace X] (ν : Measure X) (F : X → ℂ → ℂ) (b : X → ℝ) (R : ℝ) (hb : Integrable b ν)
    (hm : ∀ z : ℂ, |z.re| ≤ R → AEStronglyMeasurable (fun x => F x z) ν)
    (hc : ∀ x, ContinuousOn (F x) {z | |z.re| ≤ R}) (hd : ∀ x, DifferentiableOn ℂ (F x) {z | |z.re| < R})
    (hB : ∀ x (z : ℂ), |z.re| ≤ R → ‖F x z‖ ≤ b x) :
    DiffContOnCl ℂ (fun z => ∫ x, F x z ∂ν) {z | |z.re| < R} ∧ ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖∫ x, F x z ∂ν‖ ≤ B := by
  refine ⟨⟨fun z₀ hz₀ => ?_, ?_⟩, ∫ x, b x ∂ν, fun z hz => norm_integral_le_of_norm_le hb (.of_forall fun x => hB x z hz)⟩
  · obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (op R) z₀ hz₀
    have hs' : ∀ s ∈ Metric.ball z₀ ε, |s.re| ≤ R := fun s h => le_of_lt (hs h)
    exact (hint X ν F b z₀ ε hε hb (fun s h => hm s (hs' s h)) (fun x => (hd x).mono hs) (fun x s h => hB x s (hs' s h))).differentiableWithinAt
  · have h1 : ContinuousOn (fun z => ∫ x, F x z ∂ν) {z : ℂ | |z.re| ≤ R} :=
      continuousOn_of_dominated (fun z hz => hm z hz) (fun z hz => .of_forall fun x => hB x z hz) hb (.of_forall fun x => hc x)
    exact h1.mono (closure_minimal (fun z (hz : |z.re| < R) => le_of_lt hz) (cl R))

theorem extendZero_cases {n : ℕ} (x : Mx n ℝ) : (∃ y : GL (Fin n) ℝ, ∀ F, ex0 F x = F y) ∨ ∀ F : GL (Fin n) ℝ → ℂ, ex0 F x = 0 := by
  by_cases h : IsUnit (of x)
  · exact Or.inl ⟨h.unit, fun F => by simp only [ex0, dif_pos h]⟩
  · exact Or.inr fun F => by simp only [ex0, dif_neg h]

theorem igs (hint : JacquetFunctionals.St_hint) (n : ℕ) (R : ℝ) (P : GL (Fin n) ℝ → ℂ → ℂ) (Q : GL (Fin n) ℝ → ℂ) (c : ℝ)
    (hQ : IGc volume Q) (hm : ∀ z : ℂ, |z.re| ≤ R → IGc volume fun x => P x z)
    (hc : ∀ x, ContinuousOn (P x) {z | |z.re| ≤ R}) (hd : ∀ x, DifferentiableOn ℂ (P x) {z | |z.re| < R})
    (hb : ∀ x (z : ℂ), |z.re| ≤ R → ‖P x z‖ ≤ c * ‖Q x‖) :
    DiffContOnCl ℂ (fun z => GeneralLinearIntegral volume fun x => P x z) {z | |z.re| < R} ∧ ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖GeneralLinearIntegral volume fun x => P x z‖ ≤ B := by
  unfold IGc at hQ hm
  unfold GeneralLinearIntegral
  refine strip hint _ (fun x z => ex0 (fun y => P y z) x / md (of x).det ^ n) (fun x => c * ‖ex0 Q x / md (of x).det ^ n‖) R
    (hQ.norm.const_mul c) (fun z hz => (hm z hz).aestronglyMeasurable) (fun x => ?_) (fun x => ?_) (fun x z hz => ?_)
  · rcases extendZero_cases x with ⟨y, hy⟩ | h0
    · simp only [hy]; exact (hc y).div_const _
    · simp only [h0]; exact continuousOn_const
  · rcases extendZero_cases x with ⟨y, hy⟩ | h0
    · simp only [hy]; exact (hd y).div_const _
    · simp only [h0]; exact differentiableOn_const _
  · rcases extendZero_cases x with ⟨y, hy⟩ | h0
    · simp only [hy, norm_div]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hb y z hz) (norm_nonneg _)
    · simp only [h0]; simp

theorem side (hint : JacquetFunctionals.St_hint) (n : ℕ) (R : ℝ) (ψ : GL (Fin n) ℝ → ℂ) (θ κ : GL (Fin n) ℝ → ℂ → ℂ) (h u : GL (Fin n) ℝ → ℝ) (ρ σ C C' : ℝ)
    (hu : ∀ x, 0 < u x) (h0 : ∀ x, 0 ≤ h x)
    (hQ : IGc volume fun x => ψ x * (h x : ℂ) * (u x ^ (σ + ρ) : ℝ))
    (hm : ∀ z : ℂ, |z.re| ≤ R → IGc volume fun x => ψ x * θ x z * κ x z * (u x ^ ρ : ℝ))
    (hc : ∀ x, ContinuousOn (θ x) {z | |z.re| ≤ R}) (hd : ∀ x, DifferentiableOn ℂ (θ x) {z | |z.re| < R}) (hκ : ∀ x, Differentiable ℂ (κ x))
    (b1 : ∀ x (z : ℂ), |z.re| ≤ R → ‖θ x z‖ ≤ C * h x) (b2 : ∀ x (z : ℂ), |z.re| ≤ R → ‖κ x z‖ ≤ C' * u x ^ σ) :
    DiffContOnCl ℂ (fun z => GeneralLinearIntegral volume fun x => ψ x * θ x z * κ x z * (u x ^ ρ : ℝ)) {z | |z.re| < R} ∧
      ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖GeneralLinearIntegral volume fun x => ψ x * θ x z * κ x z * (u x ^ ρ : ℝ)‖ ≤ B := by
  refine igs hint n R (fun x z => ψ x * θ x z * κ x z * (u x ^ ρ : ℝ)) _ (C * C') hQ hm
    (fun x => ((continuousOn_const.mul (hc x)).mul (hκ x).continuous.continuousOn).mul continuousOn_const)
    (fun x => (((differentiableOn_const _).mul (hd x)).mul (hκ x).differentiableOn).mul (differentiableOn_const _)) (fun x z hz => ?_)
  have p1 : 0 ≤ u x ^ ρ := (Real.rpow_pos_of_pos (hu x) _).le
  have p2 : 0 ≤ u x ^ (σ + ρ) := (Real.rpow_pos_of_pos (hu x) _).le
  have e := mul_le_mul (b1 x z hz) (b2 x z hz) (norm_nonneg _) ((norm_nonneg _).trans (b1 x z hz))
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg p1, Real.norm_of_nonneg p2, Real.norm_of_nonneg (h0 x)]
  rw [Real.rpow_add (hu x)]
  calc ‖ψ x‖ * ‖θ x z‖ * ‖κ x z‖ * u x ^ ρ = ‖ψ x‖ * (‖θ x z‖ * ‖κ x z‖) * u x ^ ρ := by ring
    _ ≤ ‖ψ x‖ * (C * h x * (C' * u x ^ σ)) * u x ^ ρ := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.HolomorphicIntegral
