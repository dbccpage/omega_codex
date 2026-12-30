import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.UniformModerateGrowth

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ConvolutionRealPlace (exists_one_le_entryBound₂ smooth_wordDeriv_forall)

theorem main : ReductionTheory.St_mat → ConverseTheoremPreliminaries.St_r1 → DifferentiationUnderIntegralGL → InnerIntegralDecay → OscillatoryIntegralModerateGrowth := by
  intro _ h1 hdui hos1 n l r F hl0 hln hF
  obtain ⟨A, hA⟩ := exists_norm_inn_le_mul_rho hos1 (r := r) hl0 hln hF
  refine ⟨r + 2 * (r + l + 1), r + l + 1, A * ∫ x, rho l x, fun Φ hΦ => ?_⟩
  have hd := osc_derivUnderIntegral h1 hdui hos1 hl0 hln hF hΦ
  have hiv : ∀ N B, HasDerivativeGrowthBound r (N + (r + l + 1)) B Φ →
      HasDerivativeGrowthBound (r + 2 * (r + l + 1)) N ((A * ∫ x, rho l x) * B) (osc l F Φ) := by
    intro N B hB w hw g C hC hg
    rw [hd.2 w g]
    show ‖∫ x, inn l F (wd w Φ) x x g‖ ≤ _
    have hb : ∀ x, ‖inn l F (wd w Φ) x x g‖ ≤ A * B * C ^ (r + 2 * (r + l + 1)) * rho l x :=
      fun x => hA _ B (smooth_wordDeriv_forall h1 hΦ.1 w) (UB_wd_of_length_le hB hw) x g C hC hg
    calc ‖∫ x, inn l F (wd w Φ) x x g‖ ≤ ∫ x, A * B * C ^ (r + 2 * (r + l + 1)) * rho l x :=
          norm_integral_le_of_norm_le (rho_int.const_mul _) (Eventually.of_forall hb)
      _ = _ := by rw [integral_const_mul]; ring
  refine ⟨fun g => ?_, ⟨hd.1, fun N => ?_⟩, fun w => funext (hd.2 w), hiv, fun y => UM_right_translate h1 hΦ y⟩
  · obtain ⟨C, hC, hg⟩ := exists_one_le_entryBound₂ g
    obtain ⟨B, hB⟩ := hΦ.2 (r + l + 1)
    exact Integrable.mono' (rho_int.const_mul (A * B * C ^ (r + 2 * (r + l + 1))))
      (stronglyMeasurable_inn_diag hln hF (h1 n Φ hΦ.1).1 g).aestronglyMeasurable
      (Eventually.of_forall fun x => hA Φ B hΦ.1 hB x g C hC hg)
  · obtain ⟨B, hB⟩ := hΦ.2 (N + (r + l + 1))
    exact ⟨_, hiv N B hB⟩

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
