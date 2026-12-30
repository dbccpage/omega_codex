import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.LowerRankIntegrability

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

theorem main : St_row → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → IntegralIdentityForExtraEntry := by
  intro hrow _ 𝕜 _ _ _ μ hμ m n h ν ν' hν hν'
  obtain ⟨c, hc0, hc⟩ := hrow 𝕜 μ hμ.1 m ν ν' hν hν'
  refine ⟨c, hc0, ?_⟩
  intro T e W W' W'' σ E U S cf mu Φ hF hW hW' hW'' hU hS hcf0 hcf hmu hE hΦc hΦs hsup s hs
  have i1 : μ.IsAddHaarMeasure := hμ.1
  have i2 : IsProbabilityMeasure ν := hν.1
  have hFc : Continuous (SuccRankIntegrand h W W'' Φ s) := continuous_succRankIntegrand h W W'' Φ s hW.1 hW''.1 hΦc
  obtain ⟨B, R, Cc, hB1, hbd⟩ := bounds h U S cf mu Φ hS hcf hmu hΦs hsup
  obtain ⟨G, M', hG, hmaj⟩ := hF.majorantRight R s hs
  have hΦ₀ := Z0_cont (Nat.le_of_succ_le h) W W' s hW.1 hW'
  have hae : ∀ᵐ o ∂ν, IsUnitaryGL o := hν.2.1
  have hpar : ∀ y ∈ tsupport Φ, ContinuousOn (fun x : Fin m → 𝕜 => (RankinSelbergDefinitions.col m x * up h (eta y), mu x (eta y))) S := fun y hy =>
    ((GeneralLinearForms.Proofs₂.MirabolicExpansionPart1.cont_col (A := 𝕜) (n := n) (l := m)).mul continuous_const).continuousOn.prodMk
      (hmu.comp (f := fun x : Fin m → 𝕜 => (x, eta y)) (by fun_prop) fun x hx => ⟨hx, (hsup y hy).2⟩)
  have hw : ∀ y ∈ tsupport Φ, ContinuousOn (fun x : Fin m → 𝕜 => cf x (eta y)) S := fun y hy =>
    hcf.comp (f := fun x : Fin m → 𝕜 => (x, eta y)) (by fun_prop) fun x _ => ⟨Set.mem_univ _, (hsup y hy).2⟩
  have hb : ∀ y ∈ tsupport Φ, ∀ x ∈ S, ∀ p : Og 𝕜 m, IsUnitaryGL p.1 →
      ‖J0 (Z0 (Nat.le_of_succ_le h) W W' s) (RankinSelbergDefinitions.col m x * up h (eta y), mu x (eta y)) p‖ ≤ B ^ M' * G p :=
    fun y hy x hx p hp => hmaj _ _ B hB1 (hbd y hy x hx).1 (hbd y hy x hx).2.1 p hp
  have hcc : ∀ y ∈ tsupport Φ, ∀ x ∈ S, ‖cf x (eta y)‖ ≤ Cc := fun y hy x hx => (hbd y hy x hx).2.2
  have hin : ∀ y ∈ tsupport Φ, ∀ p : Og 𝕜 m, inI (fun a => SuccRankIntegrand h W W'' Φ s (up m.le_succ a * eta y) * mp a.val.det (-1)) p.1 p.2 =
      (Φ y * mp (y (Fin.last m)) (s - ((n : ℂ) - (m + 1 : ℕ)) / 2)) *
        ∫ x in S, cf x (eta y) * J0 (Z0 (Nat.le_of_succ_le h) W W' s) (RankinSelbergDefinitions.col m x * up h (eta y), mu x (eta y)) p ∂(Measure.pi fun _ => μ) := by
    intro y hy p
    rw [funext fun a => key μ h W W' W'' hW U S cf mu Φ s hcf0 hE a y (hsup y hy).1 (hsup y hy).2]
    exact iwasawaIntegrand_const_mul_integral _ _ _ _ _ _
  have hP : Integrable (fun p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) =>
      inI (fun a => SuccRankIntegrand h W W'' Φ s (up m.le_succ a * eta p.1) * mp a.val.det (-1)) p.2.1 p.2.2 / md (p.1 (Fin.last m)))
      ((Measure.pi fun _ => μ).prod (ν.prod (Measure.pi fun _ => μ))) := by
    have hm1 : Measurable fun p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) =>
        inI (fun a => SuccRankIntegrand h W W'' Φ s (up m.le_succ a * eta p.1) * mp a.val.det (-1)) p.2.1 p.2.2 :=
      (J0_meas (Z1 (SuccRankIntegrand h W W'' Φ s)) (continuous_Z1 _ hFc)).comp ((meas_eta.comp measurable_fst).prodMk measurable_snd)
    have hm2 : Measurable fun p : (Fin (m + 1) → 𝕜) × GL (Fin m) 𝕜 × (Fin m → 𝕜) => ((md (p.1 (Fin.last m)) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (GeneralLinearForms.Proofs₂.ParameterTestIntegral.modulus_continuous₂.measurable.comp ((measurable_pi_apply _).comp measurable_fst))
    have hD := (integrable_mul_modulusPow_last μ Φ hΦc hΦs (fun y hy => (hsup y hy).1) (s - ((n : ℂ) - (m + 1 : ℕ)) / 2 - 1)).norm.mul_prod
      (((hG.const_mul (B ^ M')).const_mul Cc).mul_const ((Measure.pi fun _ : Fin m => μ).real S))
    refine hD.mono' (hm1.div hm2).aestronglyMeasurable ?_
    have a2 : ∀ᵐ p ∂((Measure.pi fun _ : Fin (m + 1) => μ).prod (ν.prod (Measure.pi fun _ : Fin m => μ))), IsUnitaryGL p.2.1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hae)
    filter_upwards [a2] with p hp
    by_cases hy : p.1 ∈ tsupport Φ
    · rw [hin p.1 hy p.2, mp_sub_one (hsup _ hy).1, mul_div_right_comm, ← mul_div_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_left (K_bd μ S hS _ _ _ (B ^ M') Cc G (hb p.1 hy) (hcc p.1 hy) p.2 hp) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy]
      by_cases h0 : p.1 (Fin.last m) = 0
      · rw [h0, modulus_zero₃]; simp
      · rw [lower_rank_integrand_eq_zero h W W'' Φ s p.1 hy h0, iwasawaIntegrand_zero]; simp
  have hR := hc (SuccRankIntegrand h W W'' Φ s) hFc.measurable (fun u g hu => succRankIntegrand_unipotent_mul h W W'' Φ s hW hW'' u g hu)
  have hI : INi μ ν' (SuccRankIntegrand h W W'' Φ s) := hR.1.2 hP
  refine ⟨hI, ?_⟩
  show UnipotentQuotientIntegral₄ μ ν' (SuccRankIntegrand h W W'' Φ s) = _
  rw [hR.2 hI]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only []
  by_cases hy : y ∈ tsupport Φ
  · have hQ := K_outer μ ν S hS _ (hpar y hy) _ (hw y hy) _ hΦ₀ (B ^ M') Cc G hG hae (hb y hy) (hcc y hy)
    have e1 : UnipotentQuotientIntegral₄ μ ν (fun a => SuccRankIntegrand h W W'' Φ s (up m.le_succ a * eta y) * mp a.val.det (-1)) =
        (Φ y * mp (y (Fin.last m)) (s - ((n : ℂ) - (m + 1 : ℕ)) / 2)) *
        ∫ p, ∫ x in S, cf x (eta y) * J0 (Z0 (Nat.le_of_succ_le h) W W' s) (RankinSelbergDefinitions.col m x * up h (eta y), mu x (eta y)) p ∂(Measure.pi fun _ => μ)
          ∂(ν.prod (Measure.pi fun _ => μ)) := by
      rw [integral_prod _ hQ, ← integral_const_mul]
      unfold UnipotentQuotientIntegral₄
      refine integral_congr_ae (Eventually.of_forall fun o => ?_)
      simp only []
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => hin y hy (o, t))
    rw [e1, K_swap μ ν S hS _ (hpar y hy) _ (hw y hy) _ hΦ₀ (B ^ M') Cc G hG hae (hb y hy) (hcc y hy), mp_sub_one (hsup y hy).1]
    have e2 : ∫ x in S, cf x (eta y) * ∫ p, J0 (Z0 (Nat.le_of_succ_le h) W W' s) (RankinSelbergDefinitions.col m x * up h (eta y), mu x (eta y)) p
          ∂(ν.prod (Measure.pi fun _ => μ)) ∂(Measure.pi fun _ => μ) =
        ∫ x in S, cf x (eta y) * ze μ ν (Nat.le_of_succ_le h) (fun g => W (g * (RankinSelbergDefinitions.col m x * up h (eta y)))) (fun g => W' (g * mu x (eta y))) s
          ∂(Measure.pi fun _ => μ) := by
      refine setIntegral_congr_fun hS.measurableSet fun x hx => ?_
      rw [integral_prod _ (J0_int μ ν _ hΦ₀ _ (B ^ M') G hG hae (hb y hy x hx))]
      rfl
    rw [e2]; ring
  · rw [image_eq_zero_of_notMem_tsupport hy]
    by_cases h0 : y (Fin.last m) = 0
    · rw [h0, modulus_zero₃]; simp
    · rw [lower_rank_integrand_eq_zero h W W'' Φ s y hy h0]
      unfold UnipotentQuotientIntegral₄
      simp [iwasawaIntegrand_zero]

end GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
