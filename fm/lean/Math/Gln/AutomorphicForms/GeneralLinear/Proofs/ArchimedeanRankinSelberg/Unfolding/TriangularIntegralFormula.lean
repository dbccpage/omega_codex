import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.LeftIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.LeftTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def rr (b : Tri r → 𝕜) : ℝ := ∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1)

lemma triangularDensity_nonneg (b : Tri r → 𝕜) : 0 ≤ rr b := Finset.prod_nonneg fun a _ => Real.rpow_nonneg (pow_nonneg (norm_nonneg _) _) _

lemma measurable_triangularDensity : Measurable (rr : (Tri r → 𝕜) → ℝ) := by
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  exact Finset.measurable_prod _ fun a _ => (h2.comp (measurable_pi_apply _)).pow_const _

lemma T_meas : Measurable fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1 := by
  have := sc (𝕜 := 𝕜) (n := r)
  exact (LowerTriangularIntegration.measurable_lw.comp measurable_snd).mul measurable_fst

lemma keyK (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin r) 𝕜)) [SFinite ν] (c : ℝ) (hc : 0 < c)
    (hmap : (ν.prod ((Measure.pi fun _ : Tri r => μ).withDensity fun b => ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1)))).map (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1) = ENNReal.ofReal c • mG μ r)
    (hhg : ∀ F : GL (Fin r) 𝕜 → ℂ, (IGc μ F ↔ Integrable F (mG μ r)) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂mG μ r)
    (F : GL (Fin r) 𝕜 → ℂ) (hF : Measurable F) (hI : Integrable (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => F (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * ((rr p.2 : ℝ) : ℂ)) (ν.prod (Measure.pi fun _ => μ))) :
    IGc μ F ∧ (c : ℂ) * GeneralLinearIntegral μ F = ∫ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), F (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * ((rr p.2 : ℝ) : ℂ) ∂(ν.prod (Measure.pi fun _ => μ)) := by
  have hρ : Measurable fun b : Tri r → 𝕜 => ENNReal.ofReal (rr b) := measurable_triangularDensity.ennreal_ofReal
  have hρ2 : Measurable fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ENNReal.ofReal (rr p.2) := hρ.comp measurable_snd
  have hlt : ∀ᵐ p : GL (Fin r) 𝕜 × (Tri r → 𝕜) ∂(ν.prod (Measure.pi fun _ => μ)), ENNReal.ofReal (rr p.2) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have e0 : ν.prod ((Measure.pi fun _ : Tri r => μ).withDensity fun b => ENNReal.ofReal (rr b)) = (ν.prod (Measure.pi fun _ : Tri r => μ)).withDensity fun p => ENNReal.ofReal (rr p.2) :=
    prod_withDensity_right hρ
  have es : ∀ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), (ENNReal.ofReal (rr p.2)).toReal • F (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) = F (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) * ((rr p.2 : ℝ) : ℂ) := fun p => by
    rw [ENNReal.toReal_ofReal (triangularDensity_nonneg _), Complex.real_smul, mul_comm]
  have hmap' : ((ν.prod (Measure.pi fun _ : Tri r => μ)).withDensity fun p => ENNReal.ofReal (rr p.2)).map (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1) = ENNReal.ofReal c • mG μ r := by
    rw [← e0]; exact hmap
  have I1 : Integrable (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => F (ArchimedeanWhittakerIntegrals.lw p.2 * p.1)) ((ν.prod (Measure.pi fun _ : Tri r => μ)).withDensity fun p => ENNReal.ofReal (rr p.2)) := by
    rw [integrable_withDensity_iff_integrable_smul' hρ2 hlt]
    simp only [es]; exact hI
  have I2 : Integrable F (ENNReal.ofReal c • mG μ r) := by
    rw [← hmap']; exact (integrable_map_measure hF.aestronglyMeasurable T_meas.aemeasurable).mpr I1
  have I3 : Integrable F (mG μ r) := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp I2
  refine ⟨(hhg F).1.mpr I3, ?_⟩
  rw [(hhg F).2]
  have j1 : ∫ x, F x ∂(ENNReal.ofReal c • mG μ r) = (c : ℂ) * ∫ x, F x ∂mG μ r := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
  rw [← j1, ← hmap', integral_map T_meas.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hρ2 hlt]
  simp only [es]

end GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
