import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.TwistedLine

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinVerticalLines
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.RealGroupAdmissibility (sd_vol)
open GeneralLinearForms.Proofs₂.FiniteSeriesCharacterTriviality (modulus_mul₉)
open GeneralLinearForms.Proofs₂.EisensteinSumOfSystems (line_mono wf_mono)

theorem shift_append_shift (L L' : List CharacterEntry) (z : ℂ) : shiftExponents (L' ++ shiftExponents L (- -z)) (-z) = shiftExponents L' (-z) ++ L := by
  unfold shiftExponents
  rw [List.map_append, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id L]
  congr 1; funext x
  exact Prod.ext rfl (by simp)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → GodementJacquet.St_ht2 → EisensteinSums.DetTwistSatake → EisensteinSums.EisensteinSumMajorant → EisensteinSums.RightLineFamilyIsEisensteinSum → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → GodementJacquetEquationOfIntegral → InducingSectionGodementJacquet → EisensteinFamilyOnVerticalLine := by
  intro hb hc hl _ hm _ ht ht2 htw hM hY hP hC hG k _ _ _ _ A i l m S a b Φ Φ' β β' ω ω' hml hA0 hne hU hA hA' hω hω'
  obtain ⟨M₁, ε₁, Wf₁, R₁, m1, w1, H1⟩ := oneLine hb hc hl hm ht hM hY hP hC hG A i l (m + 1) hml S a b Φ Φ' β β' ω ω' hA0 hne hU hA hA' hω hω'
  obtain ⟨M₂, ε₂, Wf₂, R₂, m2, w2, H2⟩ := oneLine hb hc hl hm ht hM hY hP hC hG A l i (m + 1) (by omega) S b a Φ' Φ β' β ω' ω hA0 hne hU hA' hA hω' hω
  obtain ⟨w3, T⟩ := twLine hb hc hl hm ht ht2 htw i l (m + 1) (1 : k) S a b ω ω' hml M₂ ε₂ Wf₂ w2
  obtain ⟨C₁, r₁, E₁, cc₁, L1, K1⟩ := H1 (max (max R₁ R₂) 1) (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C₂, r₂, E₂, cc₂, L2, K2⟩ := H2 (max (max R₁ R₂) 1) (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨C₃, r₃, L3⟩ := T _ _ _ _ _ L2
  have n1 : ∀ v, ‖pv v (M₁ * M₂).val‖ ≤ ‖pv v M₁.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (m2.2.1 v)
  have n2 : ∀ v, ‖pv v (M₁ * M₂).val‖ ≤ ‖pv v M₂.val‖ := fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (m1.2.1 v)
  have e0 : 0 < min ε₁ (min ε₂ (1 / 2)) := lt_min w1.pos w3.pos
  have R0 : 0 < max (max R₁ R₂) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨M₁ * M₂, min ε₁ (min ε₂ (1 / 2)), Wf₁, _, max (max R₁ R₂) 1, max |C₁| |C₃|, max r₁ r₃, E₁, _, cc₁, _, R0, modulus_mul₉ m1 m2,
    wf_mono w1 e0 (min_le_left _ _), wf_mono w3 e0 (min_le_right _ _),
    line_mono ht L1 n1 (min_le_left _ _) (le_max_left _ _) (le_max_left _ _), line_mono ht L3 n2 (min_le_right _ _) (le_max_right _ _) (le_max_right _ _),
    K1, fun z hz τ => ?_⟩
  have h1 := gg_exp_lnd_mul hc hl hP A τ _ _ (K2 (-z) (by rw [Complex.neg_re, hz, neg_neg]) τ) z
  rw [shift_append_shift] at h1
  exact (hP ℝ volume sd_vol _ _ (jA A τ) _ _ h1).1 _ List.perm_append_comm

end GeneralLinearForms.Proofs₂.EisensteinVerticalLines
