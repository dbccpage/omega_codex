import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.DoubleIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingZetaIntegralFubini
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_ht2 → AllBlockMatrixIdentities → St_lin → ZetaIntegrandIntegrable → BandVolumeFinite → RapidDecayStability → St_dz2 := by
  intro hB _ hH _ hBl _ hZi hBandProperty hRd
  intro k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hLc hGl i l r z c w y ω j₂ hCp hj
  have hl : IdeleLogNormProperties k := hB.ln k
  obtain ⟨hemb, Ch, c', hCh⟩ := hGl.hm l
  obtain ⟨σ₀, hσ₀⟩ := (hZi K μ Kp Ts hLc l (c' * r)).2
  haveI := hLc.haar
  haveI : SigmaFinite (muM μ l l) := by unfold muM; infer_instance
  have hi : 0 < i := hCp.1
  haveI : IsFiniteMeasure (mb k i w) := ⟨by
    unfold mb; rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono fun g (hg : lnd g ∈ Set.Ico (0 : ℝ) w) =>
      show lnd g ∈ Set.Icc (0 : ℝ) w from Set.Ico_subset_Icc_self hg) ((hBandProperty k i hi).1 0 w)⟩
  refine ⟨σ₀ + ((l : ℝ) + 1) / 2 - (i : ℝ) / 2, fun s hs S' b e he D hD Θ hΘ hP => ?_⟩
  funext d
  obtain ⟨Cb, hCb0, hCb⟩ := bound (hH k i) (hH k l) (hH k (i + l)) (hBl (Ad k) i l) r w y hΘ hP (hRd k i e he.rd).1
  have hDd := hLc.dec l D hD
  have hre : (s + (i : ℂ) / 2 - ((l : ℂ) + 1) / 2).re = s.re + (i : ℝ) / 2 - ((l : ℝ) + 1) / 2 := by
    have h1 : s + (i : ℂ) / 2 - ((l : ℂ) + 1) / 2 = s + (((i : ℝ) / 2 - ((l : ℝ) + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.add_re, Complex.ofReal_re]; ring
  have hint := hσ₀ (s + (i : ℂ) / 2 - ((l : ℂ) + 1) / 2).re (by rw [hre]; linarith) D hDd.1.measurable hDd.2.1
  rw [lhs (hBl (Ad k) i l) μ ι j₂ hj w y e Θ D s d, rhs hl ι (fun x => (hGl.pr.2 l x).2.2.1) μ w y e Θ D s d,
    integral_integral_swap (integ hl (hH k l) μ hCb0 hCb hCh he.mg.1 hΘ.1 hDd.1 hemb hint d)]

end GeneralLinearForms.GodementJacquet.PairingZetaIntegralFubini
