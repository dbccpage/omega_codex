import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.LocalIdentification
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.ConvolutionOperator
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → GeneralLinearForms.LocalZetaFunction.St_mod → GeneralLinearForms.LocalZetaFunction.ModulusWithGivenComponent → GeneralLinearForms.LocalZetaFunction.LevelIffLocalLevel → GeneralLinearForms.LocalZetaFunction.RamifiedGaussSumTransform := by
  intro hbas _ hlcF2 hlin hcmp hq1 hlcF _ _ _ _ k _ _ v n μ _ χ ρ t _ hChr hram ht0 ht
  have hb := hbas k
  have hc := hcmp k n
  have := (hlcF k v).1
  have hL := hlcF2 k v μ inferInstance
  have hU : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => ((hb.nrm v x).2.2 y).2
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have hq : 2 ≤ q v := (hq1 k).1 v
  have hn : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [this, _root_.zpow_neg, zpow_one]
  have h1 : ‖ϖ.val‖ < 1 := by rw [hn]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hdisc : ∀ x : v.adicCompletion k, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖ϖ.val‖ ^ j := fun x hx => by
    obtain ⟨j, hj⟩ := exists_norm_eq_residueCard_zpow hb v x hx
    exact ⟨j, by rw [hj, hn, _root_.inv_zpow, _root_.zpow_neg]⟩
  have hIT := fun (m : Mx n (v.adicCompletion k)) H => int_tr μ m H
  have hIL : ∀ g : Matrix (Fin n) (Fin n) (v.adicCompletion k), ‖g.det‖ = 1 → ∀ H : Mx n (v.adicCompletion k) → ℂ,
      ∫ x, H (of.symm (g * of x)) ∂muM μ n n = ∫ x, H x ∂muM μ n n := fun g hg H => by
    have hne : g.det ≠ 0 := fun h => by rw [h, norm_zero] at hg; exact zero_ne_one hg
    exact GeneralLinearForms.GodementJacquet.ZetaCutoffLimit.int_left hlin hL (Matrix.nonsingInvUnit g (isUnit_iff_ne_zero.2 hne)) hg H
  have hram' : ∃ x : v.adicCompletion k, ‖x‖ = 1 ∧ LocalCharacterExtendZero χ v x ≠ 1 := by
    obtain ⟨x, hx, hx1⟩ := hram
    exact ⟨x.val, hx, by rw [Xi_unit]; exact hx1⟩
  have ht' : ∀ x : v.adicCompletion k, x ≠ 0 → ‖x - 1‖ ≤ ‖t‖ → LocalCharacterExtendZero χ v x = 1 := fun x hx hx1 => by
    have := ht (Units.mk0 x hx) hx1
    rwa [← Xi_unit] at this
  obtain ⟨c, hA, u, hu, hu1, hΞ⟩ := cond hU ϖ.val ϖ.ne_zero h1 hdisc (LocalCharacterExtendZero χ v) hram' t ht0 ht'
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [truncatedCharacter_one_eq hb hc]
    exact isLocallyConstant_and_hasCompactSupport_character hU (LocalCharacterExtendZero χ v) (pow_pos hp _) (pow_lt_one₀ hp.le h1 (by omega)) hA
  · intro κ hκ y
    rw [fourier_truncatedCharacter_one_eq hb hc, fourier_truncatedCharacter_one_eq hb hc]
    have e := F_left μ hU (LocalCharacterExtendZero χ v) (fun x => psi (ev v x)) hIL (inM_transpose ((mem_maximalCompact_iff_isIntegralUnimodular hb hc v κ).1 hκ)) y (of.symm (κ.val * of y)) (fun x _ => by rw [matrixPairing_transpose_mul])
    rw [det_transpose] at e
    have e2 : LocalCharacterExtendZero χ v κ.val.det = cu χ v (GeneralLinearGroup.det κ) := Xi_unit χ v (GeneralLinearGroup.det κ)
    have hne : cu χ v (GeneralLinearGroup.det κ) ≠ 0 := by
      intro h
      have := localCharacter_map_mul χ v (GeneralLinearGroup.det κ) (GeneralLinearGroup.det κ)⁻¹
      rw [mul_inv_cancel, localCharacter_map_one, h, zero_mul] at this
      exact one_ne_zero this
    rw [e2] at e
    rw [e, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · obtain ⟨ζ, hζ, h⟩ := fin μ hU ϖ.val ϖ.ne_zero h1 hdisc (LocalCharacterExtendZero χ v) (fun x => psi (ev v x)) ρ hChr.pos hChr.add hChr.one hChr.non hIT hIL c hA u hu hu1 hΞ
    refine ⟨(Units.mk0 ζ hζ)⁻¹, fun y hy => ?_⟩
    rw [fourier_truncatedCharacter_one_eq hb hc] at hy
    have hw := h y hy
    refine ⟨Matrix.nonsingInvUnit _ (isUnit_iff_ne_zero.2 (det_ne_zero_of_InM hw)), (mem_maximalCompact_iff_isIntegralUnimodular hb hc v _).2 hw, fun a b => ?_⟩
    change y a b = ζ⁻¹ * (ζ * y a b)
    rw [inv_mul_cancel_left₀ hζ]

end GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
