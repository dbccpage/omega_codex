import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EisensteinSeries.SectionUnderLevi
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.LogarithmicHeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

open GeneralLinearForms.Proofs₂.RealCapelliEigenvalues (split)
open GeneralLinearForms.Proofs₂.RealGroupAdmissibility (sd_vol)

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.St_ht → GodementJacquet.St_ht2 → EisensteinSums.BigCellSectionWellDefined → EisensteinSums.BigCellSectionBound → EisensteinSums.BigCellSectionContinuous → EisensteinSums.BigCellSectionInvariance → ArchimedeanRankinSelberg.St_up → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → InducingSectionGodementJacquet := by
  intro hb ht ht2 hF hB hC hI hup hP k _ _ _ _ A i l S M b₀ Φ Φ' β β' z _ hE r hΦ hΦ' hG hG' τ
  have hS : SecD S M b₀ Φ Φ' := hE.toSecD
  have hsd := sd_vol
  have hlgA := GeneralLinearForms.Proofs₂.ApproximationLogarithmicHeight.main hb.bas hb.cmp ht
  obtain ⟨r', hmg⟩ := exists_moderateGrowth_section hb ht ht2 hF hB hC S M b₀ Φ Φ' z r hS hΦ hΦ'
  set f := sec S M b₀ Φ Φ' z with hf
  have H := ht k (i + l)
  have core : ∀ h : G k (i + l), GG volume (MonoidHom.id _) (β τ ++ shiftExponents (β' τ) (-z)) fun x : GL (Fin (i + l)) ℝ => f (jA A τ x * h) := by
    intro h
    have mg2 : HasModerateGrowthOfOrder r' fun g => f (g * h) := by
      obtain ⟨c1, C, hCb⟩ := hmg
      refine ⟨c1.comp (continuous_id.mul continuous_const), |C| * hh h ^ r', fun g => ?_⟩
      have g0 : 0 ≤ hh (g * h) := zero_le_one.trans (H.one _).1
      calc ‖f (g * h)‖ ≤ C * hh (g * h) ^ r' := hCb _
        _ ≤ |C| * hh (g * h) ^ r' := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg g0 _)
        _ ≤ |C| * (hh g * hh h) ^ r' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g0 ((H.one g).2.2.2 h) _) (abs_nonneg _)
        _ = _ := by rw [mul_pow]; ring
    have lg : LG (MonoidHom.id _) fun x : GL (Fin (i + l)) ℝ => f (jA A τ x * h) := by
      have := translate_comp_class_id (jA A τ) _ (hlgA k A (i + l) τ r' _ mg2) 1
      simpa only [one_mul] using this
    refine hup ℝ volume hsd i l (β τ) (shiftExponents (β' τ) (-z)) _ lg (fun u g => ?_) (fun m₂ g => ?_) fun m₁ g => ?_
    · obtain ⟨u', hu'⟩ := exists_jA_hi_eq_uni (k := k) A τ u
      show f (jA A τ (hi u * g) * h) = f (jA A τ g * h)
      rw [map_mul, hu', mul_assoc]
      exact (hI k i l S M b₀ Φ Φ' z hS).1 u' _
    · obtain ⟨K, a₁, d₁, hK⟩ := sec_levi hb hF S M b₀ Φ Φ' z hS (jA A τ g * h)
      refine gaugeCondition_congr volume _ _ (gaugeCondition_const_mul volume _ _ _ (gaugeCondition_restrict_archEmbedding_mul hP hsd A τ (β τ) Φ (hG τ) a₁)
        (K * exp (-((i : ℂ) * lnd (jA A τ m₂ : G k l)) / 2 - z * lnd (jA A τ m₂ : G k l)) * Φ' (jA A τ m₂ * d₁))) fun m₁ => ?_
      show f (jA A τ (bl m₁ m₂ * g) * h) * mp m₁.val.det (-(l : ℂ) / 2) = _
      rw [map_mul, jA_bl_eq_bl hb.cmp, mul_assoc, hf, hK, logNormDet_jA (hb.cmp k i)]
      have e : exp (((l : ℂ) * (Real.log (md m₁.val.det) : ℝ) - i * lnd (jA A τ m₂ : G k l)) / 2 - z * lnd (jA A τ m₂ : G k l)) *
          mp m₁.val.det (-(l : ℂ) / 2) = exp (-((i : ℂ) * lnd (jA A τ m₂ : G k l)) / 2 - z * lnd (jA A τ m₂ : G k l)) := by
        unfold mp; rw [← Complex.exp_add]; congr 1; ring
      rw [← e]; ring
    · obtain ⟨K, a₁, d₁, hK⟩ := sec_levi hb hF S M b₀ Φ Φ' z hS (jA A τ g * h)
      refine gaugeCondition_congr volume _ _ (gaugeCondition_const_mul volume _ _ _ (gg_mul_mp_det hP hsd (β' τ) _ (gaugeCondition_restrict_archEmbedding_mul hP hsd A τ (β' τ) Φ' (hG' τ) d₁) z)
        (K * exp ((l : ℂ) * lnd (jA A τ m₁ : G k i) / 2) * Φ (jA A τ m₁ * a₁))) fun m₂ => ?_
      show f (jA A τ (bl m₁ m₂ * g) * h) * mp m₂.val.det ((i : ℂ) / 2) = _
      rw [map_mul, jA_bl_eq_bl hb.cmp, mul_assoc, hf, hK, logNormDet_jA (hb.cmp k l)]
      have e : exp (((l : ℂ) * lnd (jA A τ m₁ : G k i) - i * (Real.log (md m₂.val.det) : ℝ)) / 2 - z * (Real.log (md m₂.val.det) : ℝ)) *
          mp m₂.val.det ((i : ℂ) / 2) = exp ((l : ℂ) * lnd (jA A τ m₁ : G k i) / 2) * mp m₂.val.det (-z) := by
        unfold mp; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc _ = K * (exp (((l : ℂ) * lnd (jA A τ m₁ : G k i) - i * (Real.log (md m₂.val.det) : ℝ)) / 2 - z * (Real.log (md m₂.val.det) : ℝ)) *
            mp m₂.val.det ((i : ℂ) / 2)) * Φ (jA A τ m₁ * a₁) * Φ' (jA A τ m₂ * d₁) := by ring
        _ = _ := by rw [e]; ring
  refine gg_of_forall_gg_id volume (jA A τ) _ f (hlgA k A (i + l) τ r' f hmg) fun g => ?_
  obtain ⟨y, h, rfl, hc⟩ := split A τ g
  have h1 := (hP ℝ volume hsd (i + l) _ (MonoidHom.id _) _ _ (core h)).2.2.1 y
  refine gaugeCondition_congr volume _ _ h1 fun x => ?_
  show f (h * jA A τ y * jA A τ x) = f (jA A τ (y * x) * h)
  rw [mul_assoc, ← map_mul, hc]

end GeneralLinearForms.Proofs₂.EisensteinSections
