import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Entire

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r m : ℕ} {S : Type} [TopologicalSpace S]

theorem mp_one (s : ℂ) : mp (1 : 𝕜) s = 1 := by simp [mp, md]

theorem mp_real (t : Fin r → 𝕜) : ∃ ρ : ℝ, 0 < ρ ∧ ∏ i : Fin r, mp (t i) (2 * i.val - r) = ρ := by
  refine ⟨∏ i : Fin r, Real.exp ((2 * i.val - r) * Real.log (md (t i))), Finset.prod_pos fun i _ => Real.exp_pos _, ?_⟩
  push_cast
  rfl

theorem diagonal_mk0_one (h : ∀ i : Fin r, (fun _ => (1 : 𝕜)) i ≠ 0) :
    dg (fun i => Units.mk0 ((fun _ => (1 : 𝕜)) i) (h i)) = 1 := by
  apply Units.ext
  show (diagonal fun i => (1 : 𝕜)) = 1
  exact diagonal_one

theorem re_pos {z w : ℂ} (hz : ‖z - 1‖ < 1 / 4) (hw : ‖w - 1‖ < 1 / 4) : 0 ≤ (z * w).re := by
  have h1 : z * w = 1 + ((z - 1) * (w - 1) + (z - 1) + (w - 1)) := by ring
  have h2 : ‖(z - 1) * (w - 1) + (z - 1) + (w - 1)‖ ≤ 1 := by
    refine norm_add₃_le.trans ?_
    rw [norm_mul]
    nlinarith [norm_nonneg (z - 1), norm_nonneg (w - 1)]
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  rw [h1, Complex.add_re, Complex.one_re]; linarith

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
variable (ν : Measure (GL (Fin r) 𝕜)) [IsProbabilityMeasure ν] (μ₁ : Measure (Fin r → 𝕜)) [SFinite μ₁]
  [IsFiniteMeasureOnCompacts μ₁] [μ₁.IsOpenPosMeasure] (μ₂ : Measure (Fin r → Fin m → 𝕜)) [SFinite μ₂]
  [IsFiniteMeasureOnCompacts μ₂] [μ₂.IsOpenPosMeasure]

theorem posJ (hK : IsCompact {o : GL (Fin r) 𝕜 | IsUnitaryGL o}) (hae : ∀ᵐ o ∂ν, IsUnitaryGL o)
    (hpos : ∀ V ∈ 𝓝 (1 : GL (Fin r) 𝕜), 0 < ν V)
    (Φ : S × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) → ℂ) (hΦ : Continuous Φ) (hS : Sp Φ) (s : S) (w : ℂ) (hw : w ≠ 0)
    (hRe : ∀ (t : Fin r → 𝕜ˣ) o Y, IsUnitaryGL o → 0 ≤ (Φ (s, dg t * o, Y) / w).re) (hv : Φ (s, 1, 0) = w) :
    ∫ p, ParametrisedIntegrand Φ s p ∂((ν.prod μ₁).prod μ₂) ≠ 0 := by
  have hi := integrable_parametrisedIntegrand ν μ₁ μ₂ hK hae Φ hΦ hS s
  have hfi : Integrable (fun p => (ParametrisedIntegrand Φ s p / w).re) ((ν.prod μ₁).prod μ₂) := (hi.div_const w).re
  have hf0 : 0 ≤ᵐ[(ν.prod μ₁).prod μ₂] fun p => (ParametrisedIntegrand Φ s p / w).re := by
    refine (ae_unitary_prod_prod ν μ₁ μ₂ hae).mono fun p hp => ?_
    show 0 ≤ (ParametrisedIntegrand Φ s p / w).re
    unfold ParametrisedIntegrand inI
    split_ifs with h
    · obtain ⟨ρ, hρ, e⟩ := mp_real p.1.2
      rw [e, mul_div_right_comm, Complex.re_mul_ofReal]
      exact mul_nonneg (hRe _ _ _ hp) hρ.le
    · simp
  have hp0 : ParametrisedIntegrand Φ s (((1 : GL (Fin r) 𝕜), fun _ => (1 : 𝕜)), (0 : Fin r → Fin m → 𝕜)) = w := by
    have h : ∀ i : Fin r, (fun _ => (1 : 𝕜)) i ≠ 0 := fun _ => one_ne_zero
    unfold ParametrisedIntegrand inI
    rw [dif_pos h, diagonal_mk0_one h]
    simp [mp_one, hv]
  have hU : {p : IntegrationDomain 𝕜 r m | ∀ i, p.1.2 i ≠ 0} ∈ 𝓝 (((1 : GL (Fin r) 𝕜), fun _ => (1 : 𝕜)), (0 : Fin r → Fin m → 𝕜)) :=
    openU.mem_nhds fun _ => one_ne_zero
  have hc : ContinuousAt (fun p => (ParametrisedIntegrand Φ s p / w).re) (((1 : GL (Fin r) 𝕜), fun _ => (1 : 𝕜)), (0 : Fin r → Fin m → 𝕜)) :=
    Complex.continuous_re.continuousAt.comp (((continuousOn_integrand_torus_ne_zero Φ hΦ s).continuousAt hU).div_const w)
  have hn : Function.support (fun p => (ParametrisedIntegrand Φ s p / w).re) ∈
      𝓝 (((1 : GL (Fin r) 𝕜), fun _ => (1 : 𝕜)), (0 : Fin r → Fin m → 𝕜)) := by
    have h1 : (0 : ℝ) < (ParametrisedIntegrand Φ s (((1 : GL (Fin r) 𝕜), fun _ => (1 : 𝕜)), (0 : Fin r → Fin m → 𝕜)) / w).re := by
      rw [hp0, div_self hw]; simp
    exact (hc.eventually (lt_mem_nhds h1)).mono fun p hp => ne_of_gt hp
  obtain ⟨u, hu, v, hv', huv⟩ := mem_nhds_prod_iff.1 hn
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := mem_nhds_prod_iff.1 hu
  have hm : 0 < ((ν.prod μ₁).prod μ₂) (Function.support fun p => (ParametrisedIntegrand Φ s p / w).re) := by
    refine lt_of_lt_of_le ?_ (measure_mono huv)
    rw [Measure.prod_prod]
    refine ENNReal.mul_pos (ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hu12))) (Measure.measure_pos_of_mem_nhds μ₂ hv').ne'
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hpos u1 hu1).ne' (Measure.measure_pos_of_mem_nhds μ₁ hu2).ne'
  have hgt := (integral_pos_iff_support_of_nonneg_ae hf0 hfi).2 hm
  intro h0
  have h5 : ∫ p, (ParametrisedIntegrand Φ s p / w).re ∂((ν.prod μ₁).prod μ₂) = (∫ p, ParametrisedIntegrand Φ s p / w ∂((ν.prod μ₁).prod μ₂)).re :=
    integral_re (𝕜 := ℂ) (hi.div_const w)
  rw [h5, integral_div, h0] at hgt
  simp at hgt

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
