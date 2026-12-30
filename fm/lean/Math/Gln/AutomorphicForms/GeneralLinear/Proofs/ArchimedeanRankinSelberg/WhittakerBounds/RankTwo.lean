import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WhittakerBounds.RankTwoCentralCharacter

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoWhittakerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃ GeneralLinearForms.Proofs₂.TorusTranslation

theorem main : ArchimedeanWhittaker.St_lam → ArchimedeanWhittaker.St_wf → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.SmoothNormPolynomialGrowth → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.FourierBoundOfInversionForm → ArchimedeanRankinSelberg.OneBlockSectionInversionForm → ArchimedeanRankinSelberg.OneBlockWhittakerFourierIntegral → ArchimedeanRankinSelberg.OneBlockTorusBound := by
  intro _ hwf _ k3 hch ft0 t2s t2w μ hμ x η hη N
  obtain ⟨K1, C1, hC1, h1⟩ := small hch ft0 t2s t2w μ hμ x η hη
  obtain ⟨K2, C2, hC2, h2⟩ := large hwf k3 μ hμ x (x.2.re - η + 1 / 2) N
  refine ⟨max K1 K2, C1 * 2 ^ N + C2, fun f hf B hB y t o hy ho => ?_⟩
  have hB1 : PBk K1 f B := fun w hw => hB w (hw.trans (le_max_left _ _))
  have hB2 : PBk K2 f B := fun w hw => hB w (hw.trans (le_max_right _ _))
  have hb := B0 hB
  have hT : 0 < ‖(t 0 * (t 1)⁻¹).val‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hT1 : 0 < ‖(t 1).val‖ := norm_pos_iff.mpr (t 1).ne_zero
  have hTa : 0 < ‖(t 0 * (t 1)⁻¹).val‖ ^ (x.2.re - η + 1 / 2) := Real.rpow_pos_of_pos hT _
  have core : ‖Wf μ 1 (pr x) f (dg ![t 0 * (t 1)⁻¹, 1] * o)‖ * (1 + ‖(t 0 * (t 1)⁻¹).val‖) ^ N ≤ (C1 * 2 ^ N + C2) * B * ‖(t 0 * (t 1)⁻¹).val‖ ^ (x.2.re - η + 1 / 2) := by
    rcases le_total ‖(t 0 * (t 1)⁻¹).val‖ 1 with h | h
    · have a1 := h1 f hf B hB1 o _ ho h
      have a2 : (1 + ‖(t 0 * (t 1)⁻¹).val‖) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
      have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
      have a4 : 0 ≤ C2 * B * ‖(t 0 * (t 1)⁻¹).val‖ ^ (x.2.re - η + 1 / 2) := by positivity
      linarith
    · have a1 := h2 f hf B hB2 o _ ho h
      have a4 : 0 ≤ C1 * 2 ^ N * B * ‖(t 0 * (t 1)⁻¹).val‖ ^ (x.2.re - η + 1 / 2) := by positivity
      linarith
  have hr : (rt t 0).val = (t 0 * (t 1)⁻¹).val := by simp [rt]
  have e0 : ‖(t 0).val‖ = ‖(t 0 * (t 1)⁻¹).val‖ * ‖(t 1).val‖ := by
    rw [← norm_mul, ← Units.val_mul, inv_mul_cancel_right]
  have R : ∏ i : Fin 2, md (t i).val ^ ((fun k : ℕ => if k = 0 then x.2.re - η else x.2.re + η) i.val + (((2 : ℕ) : ℝ) - 1) / 2 - i.val) =
      ‖(t 1).val‖ ^ (2 * x.2.re) * ‖(t 0 * (t 1)⁻¹).val‖ ^ (x.2.re - η + 1 / 2) := by
    rw [Fin.prod_univ_two, mdR, mdR, e0, Real.mul_rpow hT.le hT1.le, mul_assoc, ← Real.rpow_add hT1, mul_comm]
    congr 2
    · simp; ring
    · simp; ring
  rw [R, central hch hwf μ hμ x f hf y t o hy, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, one_lt_two, if_true, Nat.reduceAdd, lt_irrefl, if_false, mul_one, hr]
  have := mul_le_mul_of_nonneg_left core (Real.rpow_nonneg hT1.le (2 * x.2.re))
  linarith

end GeneralLinearForms.Proofs₂.RankTwoWhittakerBound
