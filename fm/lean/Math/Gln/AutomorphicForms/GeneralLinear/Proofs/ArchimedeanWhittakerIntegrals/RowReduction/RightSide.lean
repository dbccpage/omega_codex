import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.FourierCoordinate

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.PartialFourierIntegrability GeneralLinearForms.Proofs₂.LastRowContinuity

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem point (hlin : ArchimedeanRankinSelberg.St_lin) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (W : GL (Fin (l + 2)) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (Φ : 𝓢(Fin (l + 2) → 𝕜, ℂ))
    (r t : 𝕜) (y : Fin l → 𝕜) :
    (md t : ℂ) * inductiveIdentityIntegrand μ W k a Φ ShiftedStandardRows (RowChangeOfVariables (r, t, y)) = F1 μ (ph μ Φ) (-r) * R3 W k a (tv 0 1 r) 0 (t, y) := by
  by_cases ht : t = 0
  · subst ht
    have d0 : dd 𝕜 ≠ 0 := by have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.one_le_realDegree₂ (𝕜 := 𝕜); omega
    simp [R3, uk, md, d0]
  · have pt : 0 < md t := by unfold md; exact pow_pos (norm_pos_iff.2 ht) _
    have e0 : (Fin.snoc (α := fun _ => Fin (l + 2) → 𝕜) (ShiftedStandardRows : Fin (l + 1) → Fin (l + 2) → 𝕜) (RowChangeOfVariables (r, t, y)) : Mx (l + 2) 𝕜) = ((XX r t y).val : Mx (l + 2) 𝕜) := by
      rw [val_eq_lastRowMatrix r t y ht]; rfl
    have e1 : md (dt (XX r t y)).val = md t := by rw [dtX r t y ht, modulus_sign_val_mul]
    have e2 : a * dt (XX r t y) = eps 𝕜 (l + 2) * a * Units.mk0 t ht := by
      ext1; rw [Units.val_mul, dtX r t y ht]; simp only [Units.val_mul, Units.val_mk0]; ring
    have e3 : RowFourierIntegral μ Φ (XX r t y) = (((md t)⁻¹ : ℝ) : ℂ) * F1 μ (ph μ Φ) (-r) := by
      rw [schwartzSection_eq_modulus_inv_mul_integral hlin μ hμ Φ, e1, ← four μ hμ Φ r]
      simp_rw [sum_mul_blockElement_inv_col_zero r t y ht]
    unfold inductiveIdentityIntegrand
    rw [e0, extendByZero_val₃, e1, e2, e3]
    unfold R3 uk
    rw [dif_neg ht]
    have e4 : ((l + 1 : ℕ) : ℝ) / 2 - (((l + 1 : ℕ) : ℝ) + 1) = -(((l + 2 : ℕ) : ℝ) - 1) / 2 + ((0 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [e4]
    have hm : ((md t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pt.ne'
    show _ = F1 μ (ph μ Φ) (-r) * (W (XX r t y) * _ * _)
    push_cast
    field_simp

theorem main : ModulusCharacterKernelRules → St_sc → ArchimedeanRankinSelberg.St_lin → RightIntegrandIntegrable → RightIntegralFourierEvaluation := by
  intro _ hsc hlin hq 𝕜 _ _ _ μ hSD l W k hW hk a Φ
  have hμ := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have cmd : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _
  set G : (Fin (l + 2) → 𝕜) → ℂ := inductiveIdentityIntegrand μ W k a Φ ShiftedStandardRows with hG
  have iG : Integrable G (Measure.pi fun _ : Fin (l + 2) => μ) := (hq 𝕜 μ hSD (l + 1) 1 W k hW hk a Φ).1 ShiftedStandardRows
  set ν : Measure (𝕜 × 𝕜 × (Fin l → 𝕜)) := μ.prod (μ.prod (Measure.pi fun _ : Fin l => μ)) with hν
  have hmap := mapXi hsc μ hμ l
  have mρ : Measurable fun q : 𝕜 × 𝕜 × (Fin l → 𝕜) => ENNReal.ofReal (md q.2.1) :=
    ENNReal.measurable_ofReal.comp (cmd.measurable.comp (measurable_fst.comp measurable_snd))
  have lt : ∀ᵐ q ∂ν, ENNReal.ofReal (md q.2.1) < ∞ := Eventually.of_forall fun q => ENNReal.ofReal_lt_top
  have aG : AEStronglyMeasurable G (Measure.map RowChangeOfVariables (ν.withDensity fun q => ENNReal.ofReal (md q.2.1))) := by rw [hmap]; exact iG.aestronglyMeasurable
  have s1 : ∫ z, G z ∂(Measure.pi fun _ : Fin (l + 2) => μ) = ∫ q, G (RowChangeOfVariables q) ∂(ν.withDensity fun q => ENNReal.ofReal (md q.2.1)) := by
    rw [← hmap, integral_map c_Xi.measurable.aemeasurable aG]
  have i1 : Integrable (fun q => G (RowChangeOfVariables q)) (ν.withDensity fun q => ENNReal.ofReal (md q.2.1)) := by
    have : Integrable G (Measure.map RowChangeOfVariables (ν.withDensity fun q => ENNReal.ofReal (md q.2.1))) := by rw [hmap]; exact iG
    exact (integrable_map_measure aG c_Xi.measurable.aemeasurable).1 this
  have i2 := (integrable_withDensity_iff_integrable_smul' mρ lt).1 i1
  have s2 := integral_withDensity_eq_integral_toReal_smul mρ lt (fun q => G (RowChangeOfVariables q))
  have tr : ∀ q : 𝕜 × 𝕜 × (Fin l → 𝕜), (ENNReal.ofReal (md q.2.1)).toReal • G (RowChangeOfVariables q) = F1 μ (ph μ Φ) (-q.1) * R3 W k a (tv 0 1 q.1) 0 (q.2.1, q.2.2) := fun q => by
    have p0 : 0 ≤ md q.2.1 := by unfold md; positivity
    rw [ENNReal.toReal_ofReal p0, Complex.real_smul]
    exact point hlin μ hμ W k a Φ q.1 q.2.1 q.2.2
  simp_rw [tr] at i2 s2
  rw [s1, s2, hν, integral_prod _ i2]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  exact integral_const_mul (L := ℂ) (F1 μ (ph μ Φ) (-r)) (fun p : 𝕜 × (Fin l → 𝕜) => R3 W k a (tv 0 1 r) 0 (p.1, p.2))

end GeneralLinearForms.Proofs₂.RowReductionRightSide
