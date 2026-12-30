import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.IntegrandComparison

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : ArchimedeanRankinSelberg.St_inf → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_th → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → ArchimedeanRankinSelberg.St_hg → ArchimedeanRankinSelberg.St_lin → St_row := by
  intro hinf hch hth hnh hhg hlin 𝕜 _ _ _ μ hμ m ν ν' hν hν'
  haveI := hμ
  haveI := hν.1
  haveI := hν'.1
  obtain ⟨c, hc0, hc⟩ := core hinf hch hth hnh hhg hlin μ ν ν' hν hν'
  obtain ⟨-, hpos, hcont, -⟩ := hch 𝕜
  refine ⟨c, hc0, fun F hF hi => ?_⟩
  obtain ⟨hI, hE⟩ := inner_integral_aux (ν'.prod (Measure.pi fun _ => μ)) ((Measure.pi fun _ => μ).prod (ν.prod (Measure.pi fun _ => μ)))
    (fun p => F (φ1 p)) (fun p => F (φ2 p)) w1 w2 (hF.comp meas_φ1) (hF.comp meas_φ2) (meas_w1 hcont) (meas_w2 hcont) c hc0 (fun ψ hψ => by
      rw [hAA μ hcont ν' (fun g => ψ (F g)) (hψ.comp hF), hBB μ hcont ν (fun g => ψ (F g)) (hψ.comp hF)]
      exact hc _ (hψ.comp hF) (fun u g hu => by simp only [hi u g hu]))
  have a1 : (fun p : GL (Fin (m + 1)) 𝕜 × (Fin (m + 1) → 𝕜) => inI F p.1 p.2) =ᵐ[ν'.prod (Measure.pi fun _ => μ)] fun p => w1 p • F (φ1 p) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_ne μ (m + 1))] with p hp
    exact inner_integrand_eq_weight_smul hpos F p.1 hp
  have a2 : (fun p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) =>
      inI (fun a => F (up m.le_succ a * eta p.1) * mp a.val.det (-1)) p.2.1 p.2.2 / md (p.1 (Fin.last m)))
      =ᵐ[(Measure.pi fun _ => μ).prod (ν.prod (Measure.pi fun _ => μ))] fun p => w2 p • F (φ2 p) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (ae_ne μ m))] with p hp
    exact f2_eq hpos F p hp
  have hiff : INi μ ν' F ↔ Integrable (fun p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) =>
      inI (fun a => F (up m.le_succ a * eta p.1) * mp a.val.det (-1)) p.2.1 p.2.2 / md (p.1 (Fin.last m)))
      ((Measure.pi fun _ => μ).prod (ν.prod (Measure.pi fun _ => μ))) := by
    rw [INi, integrable_congr a1, hI, integrable_congr a2]
  refine ⟨hiff, fun h => ?_⟩
  have h2 := hiff.1 h
  have e1 : UnipotentQuotientIntegral₄ μ ν' F = ∫ p, inI F p.1 p.2 ∂(ν'.prod (Measure.pi fun _ => μ)) := (integral_prod _ h).symm
  rw [e1, integral_congr_ae a1, hE, ← integral_congr_ae a2, integral_prod _ h2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h2.prod_right_ae] with y hy
  rw [integral_prod _ hy, UnipotentQuotientIntegral₄, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun o => integral_div _ _)
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
