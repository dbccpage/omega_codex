import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.WeightedDomination
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.TwoBlockDomination
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.NeighbourhoodMeasure

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetKernelBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one groupNorm_continuous)
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw IGc_iff_integrable_cw continuous_weighted)
open GeneralLinearForms.Proofs₂.WhittakerMellinFubini (moderateGrowth_entryNorm_pow)
open GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation (detUnit_continuous)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem modulus_unit_inv₂ (t : 𝕜ˣ) : md (t⁻¹).val = (md t.val)⁻¹ := by
  simp [md, Units.val_inv_eq_inv_val, norm_inv, inv_pow]

theorem bdK (hc : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) {K : 𝕜ˣ → ℂ} (hK : ArchimedeanWhittakerIntegrals.IsRapidDecayAtInfinity (fun t => K t⁻¹)) : ∃ M : ℕ, ∀ s : ℝ, (M : ℝ) ≤ s →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖K t‖ ≤ C * md t.val ^ s := by
  obtain ⟨-, ⟨M, C, h1⟩, h2⟩ := hK
  refine ⟨M, fun s hs => ?_⟩
  obtain ⟨D, hD⟩ := h2 s
  refine ⟨|D| + |C| * 2 ^ M, by positivity, fun t => ?_⟩
  have hp : 0 < md t.val := (hc 𝕜).2.1 _ t.ne_zero
  have hps : 0 < md t.val ^ s := Real.rpow_pos_of_pos hp s
  rcases le_total (md t.val) 1 with h | h
  · have a := hD t⁻¹ (by rw [modulus_unit_inv₂]; exact (one_le_inv₀ hp).2 h)
    beta_reduce at a
    rw [inv_inv, modulus_unit_inv₂, Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv] at a
    refine a.trans (mul_le_mul_of_nonneg_right ?_ hps.le)
    have := le_abs_self D
    have : 0 ≤ |C| * 2 ^ M := by positivity
    linarith
  · have a := h1 t⁻¹
    beta_reduce at a
    rw [inv_inv, modulus_unit_inv₂, inv_inv] at a
    have b : ((md t.val)⁻¹ + md t.val) ^ M ≤ 2 ^ M * md t.val ^ s := by
      have b1 : (md t.val)⁻¹ ≤ md t.val := (inv_le_one_of_one_le₀ h).trans h
      have b2 : ((md t.val)⁻¹ + md t.val) ^ M ≤ (2 * md t.val) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
      have b3 : md t.val ^ M ≤ md t.val ^ s := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h hs
      rw [mul_pow] at b2
      exact b2.trans (mul_le_mul_of_nonneg_left b3 (by positivity))
    calc ‖K t‖ ≤ |C| * ((md t.val)⁻¹ + md t.val) ^ M := a.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      _ ≤ |C| * (2 ^ M * md t.val ^ s) := mul_le_mul_of_nonneg_left b (abs_nonneg C)
      _ ≤ (|D| + |C| * 2 ^ M) * md t.val ^ s := by nlinarith [abs_nonneg D]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_gi → SchwartzDetKernelIntegrable := by
  intro hc hgi 𝕜 _ _ _ μ n Φ K ρ hμ hK
  have hp : ∀ x : GL (Fin n) 𝕜, 0 < md (dt x).val := fun x => (hc 𝕜).2.1 _ (dt x).ne_zero
  have cK : Continuous K := by
    have := hK.1.comp (continuous_inv (G := 𝕜ˣ))
    simpa [Function.comp_def] using this
  have cm : Continuous fun x : GL (Fin n) 𝕜 => md (dt x).val := (hc 𝕜).2.2.1.comp (Units.continuous_val.comp detUnit_continuous)
  have cF : Continuous fun x : GL (Fin n) 𝕜 => Φ x.val * K (dt x) * (md (dt x).val ^ ρ : ℝ) := by
    refine ((Φ.continuous.comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝕜))).mul (cK.comp detUnit_continuous)).mul ?_
    exact continuous_ofReal.comp (cm.rpow_const fun x => Or.inl (hp x).ne')
  refine ⟨cF, fun r => ?_⟩
  obtain ⟨M, hM⟩ := bdK hc hK
  obtain ⟨σ, hσ, h, -⟩ := hgi 𝕜 μ hμ n _ (MonoidHom.id _) _ (moderateGrowth_entryNorm_pow r) (ρ + M) Φ 1
  obtain ⟨C, hC0, hC⟩ := hM (M + σ) (by linarith)
  have h' := (IGc_iff_integrable_cw μ _).1 h
  refine (IGc_iff_integrable_cw μ _).2 (Integrable.mono' (h'.norm.const_mul C)
    (continuous_weighted (cF.mul (continuous_ofReal.comp (groupNorm_continuous.pow r)))).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
  simp only [cw, norm_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have e : md (dt x).val ^ (σ + (ρ + M)) = md (dt x).val ^ ((M : ℝ) + σ) * md (dt x).val ^ ρ := by
    rw [← Real.rpow_add (hp x)]; congr 1; ring
  simp only [norm_mul, one_mul, MonoidHom.id_apply, e, ofReal_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp x).le (M + σ))]
  have := hC (dt x)
  calc ‖Φ x.val‖ * ‖K (dt x)‖ * ‖md (dt x).val ^ ρ‖ * ‖bn x ^ r‖
      ≤ ‖Φ x.val‖ * (C * md (dt x).val ^ ((M : ℝ) + σ)) * ‖md (dt x).val ^ ρ‖ * ‖bn x ^ r‖ := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.GodementJacquetKernelBound
