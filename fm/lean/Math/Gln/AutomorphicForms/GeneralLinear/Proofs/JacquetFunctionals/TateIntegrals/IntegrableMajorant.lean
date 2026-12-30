import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.FourierTranslation

open Filter Complex MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateConditionalConvergence
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant

variable {𝕜 : Type} [RCLike 𝕜]

lemma lip (x : CharacterEntry) : ∃ L : ℝ, 0 ≤ L ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s : 𝕜, ‖s‖ < ε → ‖Kf x (s - 1) - Kf x (-1 : 𝕜)‖ ≤ L * ‖s‖ := by
  have h := (Kf_diff x (t := (-1 : 𝕜)) (by simp)).hasFDerivAt.isBigO_sub
  obtain ⟨L, hL, hb⟩ := h.exists_nonneg
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.1 hb.bound
  refine ⟨L, hL, ε, hε, fun s hs => ?_⟩
  have := @hh (s - 1) (by rw [dist_eq_norm]; simpa using hs)
  simpa using this

lemma large (x : CharacterEntry) {L ε : ℝ} (h : ∀ s : 𝕜, ‖s‖ < ε → ‖Kf x (s - 1) - Kf x (-1 : 𝕜)‖ ≤ L * ‖s‖) {τ u : 𝕜} (hτ : τ ≠ 0)
    (hu : ‖u‖ < ε * ‖τ‖) : ‖Kf x (u - τ) - Kf x (-τ)‖ ≤ L * ‖u‖ / ‖τ‖ * ‖Kf x τ‖ := by
  have hn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have e1 : u - τ = τ * (u / τ - 1) := by field_simp
  have e2 : -τ = τ * (-1) := by ring
  rw [e1, e2, Kf_mul, Kf_mul, ← mul_sub, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := h (u / τ) (by rw [norm_div, div_lt_iff₀ hn]; exact hu)
  rwa [norm_div, ← mul_div_assoc] at this

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma maj (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (a p q C1 C2 : ℝ) (ha : 0 < a) (hp : -1 < p) (hq : q < -1) :
    Integrable (fun t : 𝕜 => if md t ≤ a then C1 * md t ^ p else C2 * md t ^ q) μ := by
  have h1 : IntegrableOn (fun r : ℝ => if r ≤ a then C1 * r ^ p else C2 * r ^ q) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi ha.le]
    refine IntegrableOn.union ?_ ?_
    · have : IntegrableOn (fun r : ℝ => C1 * r ^ p) (Ioc 0 a) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 (intervalIntegral.intervalIntegrable_rpow' hp)).const_mul C1
      refine this.congr_fun (fun r hr => ?_) measurableSet_Ioc
      simp [hr.2]
    · have : IntegrableOn (fun r : ℝ => C2 * r ^ q) (Ioi a) := (integrableOn_Ioi_rpow_of_lt hq ha).const_mul C2
      refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
      simp [not_le.2 (mem_Ioi.1 hr)]
  have h2 := GeneralLinearForms.Proofs₂.CharacterPolarCoordinates.integrable_comp_modulus_of_integrableOn_Ioi μ (fun r : ℝ => ((if r ≤ a then C1 * r ^ p else C2 * r ^ q : ℝ) : ℂ)) h1.ofReal
  simpa using h2.re

end GeneralLinearForms.Proofs₂.TateConditionalConvergence
