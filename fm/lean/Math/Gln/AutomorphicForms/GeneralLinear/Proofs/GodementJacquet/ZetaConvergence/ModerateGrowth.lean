import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.ConstantTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ConverseTheoremPreliminaries.St_base → St_ht → ZetaIntegrandIntegrable → ZetaIntegralModerateGrowth := by
  intro hb hht hzi k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hL _ m n r j hj
  have ht := hht k n
  obtain ⟨hjc, C1, c, hc⟩ := hj
  have := hL.haar
  have : SigmaFinite μ := inferInstance
  obtain ⟨σ₀, hσ₀⟩ := ip (m := m) hzi hL (c * r)
  have hbd : ∀ Φ, HasModerateGrowthOfOrder r Φ → ∃ B, 0 ≤ B ∧ ∀ g u, ‖Φ (g * j u)‖ ≤ B * hh g ^ r * sz u ^ (c * r) := fun Φ hΦ => by
    obtain ⟨B, hB0, hB⟩ := bd ht hc hΦ
    exact ⟨B, hB0, fun g u => hB g u (sz u) (ZetaCutoffLimit.one_le_sz u) (ZetaCutoffLimit.bounded_by_size u)⟩
  refine ⟨fun Φ hΦ => ?_, σ₀ + (m + 1) / 2, fun s hs Ψ hΨ Φ hΦ => ?_⟩
  · obtain ⟨B, hB0, hB⟩ := bd ht hc hΦ
    exact ⟨c * r, fun g => ⟨hΦ.1.comp (continuous_const.mul hjc), B * hh g ^ r, fun x C hC hx => hB g x C hC hx⟩⟩
  · have hs' : σ₀ ≤ s.re - (m + 1) / 2 := by linarith
    have hφm : Measurable (fun x => Ψ x * ZetaCutoffLimit.ew m s x) := (hL.dec m Ψ hΨ).1.measurable.mul (ZetaCutoffLimit.measurable_ew s)
    have hG0 := integrable_sz_pow_mul_ew hσ₀ hΨ hs'
    have hIg : ∀ Φ, HasModerateGrowthOfOrder r Φ → ∀ g, Integrable (fun x => ex0 (fun y => Φ (g * j y)) x * (Ψ x * ZetaCutoffLimit.ew m s x))
        (muM μ m m) := fun Φ hΦ g => by
      obtain ⟨B, hB0, hB⟩ := hbd Φ hΦ
      exact hσ₀ _ (hΦ.1.comp (continuous_const.mul hjc)) (B * hh g ^ r) (hB g) Ψ hΨ s hs'
    obtain ⟨B, hB0, hB⟩ := hbd Φ hΦ
    simp only [ZetaCutoffLimit.localGodementJacquetZeta_eq_embeddedMatrixConvolution]
    refine ⟨⟨continuous_Zj ht hjc hφm hG0 hΦ.1 hB0 hB, _, norm_Zj_le hG0 hB⟩, fun i => ?_, fun c' Φ' hΦ' => ?_⟩
    · exact ct_Zj_comm (hb.avg k (Blk n i)) ht hjc hφm hG0 hΦ.1 hB (hIg Φ hΦ)
    · exact Zj_smul_add c' (hIg Φ hΦ) (hIg Φ' hΦ')

end GeneralLinearForms.GodementJacquet.ZetaModerateGrowth
