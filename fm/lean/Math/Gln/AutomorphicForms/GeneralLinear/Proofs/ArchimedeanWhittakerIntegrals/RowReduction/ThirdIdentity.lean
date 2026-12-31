import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.EmptyProductIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionThirdIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.RowReductionRightSide

theorem main : WhittakerTypeRightTranslate → GaussianIsSchwartz → St_c3 → GaussianApproximateIdentity → ArchimedeanWhittakerIntegrals.St_q2 → ArchimedeanWhittakerIntegrals.St_q3 := by
  intro hwtr hgsw hc3 hai hq2 𝕜 _ _ _ μ hSD n W kL kR hn hW hkL hkR hFE a g
  have hμ := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  set W' : GL (Fin (l + 2)) 𝕜 → ℂ := fun x => W (x * g) with hW'
  have wt' : IsWhittakerTypeWithGauges 1 W' := ((hwtr 𝕜 μ hμ (l + 2) 1 W g).1 hW).1
  have fe' : FEk μ (MonoidHom.id _) kL kR W' := (hwtr 𝕜 μ hμ (l + 2) 1 W g).2 kL kR hFE
  obtain ⟨iL, -, -, -⟩ := hc3 𝕜 μ hμ (l + 2) 1 W' kL wt' hkL 0 (by omega) a
  obtain ⟨-, -, cR, C, M, hb⟩ := hc3 𝕜 μ hμ (l + 2) 1 W' kR wt' hkR 0 (by omega) a
  obtain ⟨ai1, ai2⟩ := hai 𝕜 μ hSD
  set ρ : 𝕜 → ℂ := fun r => ∫ p, R3 W' kR a (tv 0 1 r) 0 p ∂μ.prod (Measure.pi fun _ => μ) with hρ
  have cρ : Continuous ρ := cR.comp continuous_transvectionUnit_zero_one
  have bρ : ∀ s, ‖ρ s‖ ≤ C * (1 + ‖s‖) ^ M := fun s => (hb (tv 0 1 s) (1 + ‖s‖) (by linarith [norm_nonneg s]) (bn_one_add_norm_tv s)).2
  have T2 := (ai2 ρ C M cρ bρ).1
  set lL : 𝕜 → ℂ := fun t => L3 W' kL a 1 0 (t, 0) with hlL
  have i0 := integral_prod_pi_fin_zero μ (L3 W' kL a 1 0)
  have ilL : Integrable lL μ := i0.2 (iL 1).1
  have E : ∀ ε : ℝ, 0 < ε → ∫ t, gau 0 ((ε : 𝕜) * t) * lL t ∂μ = ∫ s, ρ s * (((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * s)) ∂μ := by
    intro ε hε
    obtain ⟨α, hα⟩ := sca (𝕜 := 𝕜) hgsw ε hε.ne'
    have h := hq2 𝕜 μ hSD l W' kL kR wt' hkL hkR fe' a α
    simp_rw [hα] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    have : F1 μ α (-r) = ((ε ^ dd 𝕜)⁻¹ : ℝ) * gau 0 ((ε : 𝕜)⁻¹ * r) := by
      unfold F1
      simp_rw [hα]
      rw [ai1 ε (-r) hε, mul_neg, gaussian_zero_neg]
    simp only [this]
    rw [mul_comm]
  have T1 : Tendsto (fun ε : ℝ => ∫ t, gau 0 ((ε : 𝕜) * t) * lL t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, lL t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖lL t‖) ?_ ?_ ilL.norm ?_
    · exact Eventually.of_forall fun ε => ((continuous_gaussian_zero.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul ilL.aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun t => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_gaussian_zero_le_one _)
    · refine Eventually.of_forall fun t => ?_
      have c1 : Continuous fun ε : ℝ => gau 0 ((ε : 𝕜) * t) * lL t := (continuous_gaussian_zero.comp ((RCLike.continuous_ofReal).mul continuous_const)).mul continuous_const
      have := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [gaussian_zero_zero] using this
  have T2' : Tendsto (fun ε : ℝ => ∫ t, gau 0 ((ε : 𝕜) * t) * lL t ∂μ) (𝓝[>] 0) (𝓝 (ρ 0)) :=
    T2.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (E ε hε).symm)
  have fin := tendsto_nhds_unique T1 T2'
  have eL : ∀ p, L3 W kL a g 0 p = L3 W' kL a 1 0 p := fun p => by unfold L3; simp only [hW', mul_one]
  have eR : ∀ p, R3 W kR a g 0 p = R3 W' kR a (tv 0 1 0) 0 p := fun p => by unfold R3; simp only [hW', transvectionUnit_zero_one_zero, mul_one]
  simp_rw [eL, eR]
  rw [i0.1]
  exact fin

end GeneralLinearForms.Proofs₂.RowReductionThirdIdentity
