import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.DensityFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegrationFormula₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.IwasawaIntegrationMeasure GeneralLinearForms.Proofs₂.IwasawaIntegrandMeasurability GeneralLinearForms.Proofs₂.FunctionalEquationScaling

theorem modulus_pos_of_ne_zero {𝕜 : Type} [RCLike 𝕜] {t : 𝕜} (h : t ≠ 0) : 0 < md t := by
  unfold md; exact pow_pos (norm_pos_iff.mpr h) _

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.St_hg → IwasawaProductMeasureFormula → ArchimedeanRankinSelberg.St_inf := by
  intro _ hhg hink 𝕜 _ _ _ μ hμ n ν hν
  have := hν.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨c, hc, hmap0⟩ := hink 𝕜 μ hμ n ν hν
  have hM := mapΦ μ ν c hmap0
  obtain ⟨-, -, -, hB, -⟩ := hhg 𝕜 μ hμ n
  refine ⟨c, hc, fun F hF => ?_, fun F hI => ?_⟩
  · have e0 : ENNReal.ofReal c * ∫⁻ x, F x ∂mG μ n = ∫⁻ x, F x ∂(ENNReal.ofReal c • mG μ n) := by rw [lintegral_smul_measure, smul_eq_mul]
    rw [e0, ← hM, lintegral_map hF mΦ]
    exact lintegral_prod_withDensity_prod _ _ ν ρρ mρ _ (hF.comp mΦ)
  · have iG : Integrable F (mG μ n) := (hB F).1.mp hI
    have iS : Integrable F (ENNReal.ofReal c • mG μ n) := iG.smul_measure ENNReal.ofReal_ne_top
    rw [← hM] at iS
    have iK := (integrable_map_measure iS.aestronglyMeasurable mΦ.aemeasurable).mp iS
    obtain ⟨iJ', v2⟩ := integral_prod_withDensity_prod _ _ ν ρρ mρ (fun t => ENNReal.ofReal_lt_top) _ iK
    have a1 : (c : ℂ) * GeneralLinearIntegral μ F = ∫ x, F x ∂(ENNReal.ofReal c • mG μ n) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, (hB F).2, Complex.real_smul]
    rw [← hM, integral_map mΦ.aemeasurable iS.aestronglyMeasurable] at a1
    have hae : ∀ᵐ p ∂ν.prod (Measure.pi fun _ => μ : Measure (TT 𝕜 n)), ∀ i, p.2 i ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => μ) i (0 : 𝕜))
    have key : ∀ p : GL (Fin n) 𝕜 × TT 𝕜 n, (∀ i, p.2 i ≠ 0) →
        (ρρ p.2).toReal • ∫ u, (F ∘ fun q : (UnipotentCoordinates₄ 𝕜 n × TT 𝕜 n) × GL (Fin n) 𝕜 => nN q.1.1 * gm (of.symm (diagonal q.1.2) : Mx n 𝕜) * q.2) ((u, p.2), p.1) ∂(Measure.pi fun _ => μ : Measure (UnipotentCoordinates₄ 𝕜 n)) =
          inI (fun g => UnipotentIntegral₂ μ fun y => F (y * g)) p.1 p.2 := by
      intro p hp
      rw [inI_eq_ite, if_pos hp, Complex.real_smul, mul_comm]
      have e1 : (ρρ p.2).toReal = ∏ i : Fin n, md (p.2 i) ^ (2 * (i.val : ℝ) - n) :=
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (modulus_pos_of_ne_zero (hp i)).le _)
      have e2 : (∏ i : Fin n, mp (p.2 i) (2 * i.val - n)) = ((∏ i : Fin n, md (p.2 i) ^ (2 * (i.val : ℝ) - n) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← mpr _ (modulus_pos_of_ne_zero (hp i))]; congr 1; push_cast; ring
      rw [e1, e2]
      congr 1
      simp only [UnipotentIntegral₂, Function.comp, mul_assoc]
    have hINi : INi μ ν (fun g => UnipotentIntegral₂ μ fun y => F (y * g)) := iJ'.congr (hae.mono fun p hp => key p hp)
    refine ⟨hINi, ?_⟩
    rw [a1]
    unfold UnipotentQuotientIntegral₄
    rw [← integral_prod _ hINi]
    exact v2.trans (integral_congr_ae (hae.mono fun p hp => key p hp))

end GeneralLinearForms.Proofs₂.IwasawaIntegrationFormula₃
