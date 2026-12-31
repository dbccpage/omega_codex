import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.IntegrandBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanRankinSelberg.St_hg → ArchimedeanRankinSelberg.St_inf → ArchimedeanRankinSelberg.UnipotentSchwartzIntegralBound → ArchimedeanRankinSelberg.St_tor → ArchimedeanRankinSelberg.GodementJacquetConvergence₂ := by
  intro _ hiw hhg hinf hzn htor 𝕜 _ _ _ μ hSD n ν hν W hW hUn
  have hμ := hSD.1
  have := hν.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨ε, hε, A, hU⟩ := hUn
  refine ⟨ε, hε, fun Ψ s hs => ?_⟩
  obtain ⟨-, -, -, hB, -⟩ := hhg 𝕜 μ hμ n
  rw [(hB _).1]
  have he : 0 < 2 * s.re + ε - 1 := by linarith
  obtain ⟨Nt, hNt⟩ := htor 𝕜 μ hμ n (2 * s.re + ε - 1)
  have iT := hNt (fun _ => 2 * s.re + ε - 1) (fun _ => ⟨he, le_rfl⟩)
  obtain ⟨C, hC⟩ := hzn 𝕜 μ hμ n Ψ (Nt + A)
  obtain ⟨c, hc, hL, -⟩ := hinf 𝕜 μ hμ n ν hν
  have cF := contF Ψ W hW.1 (s + ((n : ℂ) - 1) / 2)
  refine ⟨cF.aestronglyMeasurable, ?_⟩
  have hH : Integrable (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => |C| * ((‖inI (fun x => (‖W x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)) p.1 p.2‖ +
      ∏ i, md (p.2 i) ^ (2 * s.re + ε - 1 - 1) * ((1 + ‖p.2 i‖) ^ Nt)⁻¹) / 2)) (ν.prod (Measure.pi fun _ => μ)) :=
    ((hU.norm.add (iT.comp_snd ν)).div_const 2).const_mul _
  have h1 := hL (fun x => ‖Ψ x.val * W x * mp x.val.det (s + ((n : ℂ) - 1) / 2)‖ₑ) cF.measurable.enorm
  have hae : ∀ᵐ t ∂(Measure.pi fun _ => μ : Measure (Fin n → 𝕜)), ∀ i, t i ≠ 0 :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => μ) i (0 : 𝕜)
  have h3 : ∫⁻ o, ∫⁻ t, ENNReal.ofReal (|C| * ((‖inI (fun x => (‖W x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)) o t‖ +
      ∏ i, md (t i) ^ (2 * s.re + ε - 1 - 1) * ((1 + ‖t i‖) ^ Nt)⁻¹) / 2)) ∂(Measure.pi fun _ => μ) ∂ν < ⊤ := by
    rw [← lintegral_prod (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) => ENNReal.ofReal (|C| * ((‖inI (fun x => (‖W x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)) p.1 p.2‖ +
      ∏ i, md (p.2 i) ^ (2 * s.re + ε - 1 - 1) * ((1 + ‖p.2 i‖) ^ Nt)⁻¹) / 2))) hH.aemeasurable.ennreal_ofReal]
    exact hH.lintegral_lt_top
  have h2 := (lintegral_mono_ae (hν.2.1.mono fun o ho => lintegral_mono_ae (hae.mono fun t ht =>
    key μ hiw W hW Ψ s ε A Nt C o ho ht (hC t o ho ht)))).trans_lt h3
  rw [← h1] at h2
  unfold HasFiniteIntegral
  by_contra hn
  rw [not_lt_top_iff.mp hn, ENNReal.mul_top (by simpa using hc)] at h2
  exact lt_irrefl _ h2

end GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
