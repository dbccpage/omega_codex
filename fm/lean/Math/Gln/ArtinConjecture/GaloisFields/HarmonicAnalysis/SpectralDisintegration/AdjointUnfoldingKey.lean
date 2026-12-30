import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.AdjointTestFunctionKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

theorem ennreal_mul_le_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

theorem l2_fin (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {u : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) :
    ∫⁻ g in Z.D, ‖u g‖ₑ ^ 2 ∂Z.μ < ∞ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hu.2.2.2.eLpNorm_lt_top
  simpa [ENNReal.rpow_two] using h

theorem adj_fun (hU : ArtinGalois.AdelicMeasuresSpectralDensities.Unimod) (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {β : RamanujanSelberg.G k r → ℂ} (hβ : IsAdelicTestFunction₂ Sg β)
    {u u' : RamanujanSelberg.G k r → ℂ} (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') :
    ∫ g in Z.D, star (Z.R β u g) * u' g ∂Z.μ = ∫ g in Z.D, star (u g) * Z.R (fun g => star (β g⁻¹)) u' g ∂Z.μ := by
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI := Z.h
  haveI : SigmaCompactSpace (RamanujanSelberg.G k r) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaFinite Z.μ := by
    first
      | exact Measure.IsHaarMeasure.sigmaFinite _
      | exact SigmaFinite.of_isFiniteMeasureOnCompacts _
  haveI : SFinite Z.μ := MeasureTheory.instSFiniteOfSigmaFinite
  obtain ⟨hRi, hIi, -, -⟩ := hU k r Z
  haveI := hRi
  haveI := hIi
  haveI : Countable (RationalGeneralLinear k r) := countable_rationalPoints₃
  have hβc : Continuous β := ArtinGaloisProofs.BoundedMeasurableKey.testFunction_continuous hβ
  have hβi : Integrable β Z.μ := hβc.integrable_of_hasCompactSupport hβ.2.2.1
  have hB : ∫⁻ h, ‖β h‖ₑ ∂Z.μ < ∞ := hβi.2
  set F : RamanujanSelberg.G k r × RamanujanSelberg.G k r → ℂ := fun p => star (β (p.1⁻¹ * p.2)) * star (u p.2) * u' p.1 with hFdef
  have hFc : Continuous F :=
    ((continuous_star.comp (hβc.comp (continuous_fst.inv.mul continuous_snd))).mul
      (continuous_star.comp (hu.1.comp continuous_snd))).mul (hu'.1.comp continuous_fst)
  have hFm : Measurable F := hFc.measurable
  have hinv : ∀ (γ : RationalGeneralLinear k r) (g g' : RamanujanSelberg.G k r), F ((γ : RamanujanSelberg.G k r) * g, (γ : RamanujanSelberg.G k r) * g') = F (g, g') := by
    intro γ g g'
    simp only [hFdef, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [hu.2.1 γ g', hu'.2.1 γ g]
  have hβ' : ∀ g, ∫⁻ g', ‖β (g'⁻¹ * g)‖ₑ ∂Z.μ = ∫⁻ h, ‖β h‖ₑ ∂Z.μ := fun g =>
    (lintegral_inv_eq_self (fun x => ‖β (x * g)‖ₑ)).trans (lintegral_mul_right_eq_self (fun x => ‖β x‖ₑ) g)
  have hβ'' : ∀ g, ∫⁻ g', ‖β (g⁻¹ * g')‖ₑ ∂Z.μ = ∫⁻ h, ‖β h‖ₑ ∂Z.μ := fun g =>
    lintegral_mul_left_eq_self (fun x => ‖β x‖ₑ) g⁻¹
  have hm1 : Measurable fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => ‖β (p.1⁻¹ * p.2)‖ₑ * ‖u p.2‖ₑ ^ 2 :=
    (hβc.comp (continuous_fst.inv.mul continuous_snd)).measurable.enorm.mul
      ((hu.1.comp continuous_snd).measurable.enorm.pow_const 2)
  have hfin : ∫⁻ g in Z.D, ∫⁻ g', ‖F (g, g')‖ₑ ∂Z.μ ∂Z.μ < ∞ := by
    have hle : ∀ g g', ‖F (g, g')‖ₑ ≤ ‖β (g⁻¹ * g')‖ₑ * ‖u g'‖ₑ ^ 2 + ‖β (g⁻¹ * g')‖ₑ * ‖u' g‖ₑ ^ 2 := by
      intro g g'
      simp only [hFdef, enorm_mul]
      rw [show ‖star (β (g⁻¹ * g'))‖ₑ = ‖β (g⁻¹ * g')‖ₑ from by simp [enorm_eq_nnnorm],
        show ‖star (u g')‖ₑ = ‖u g'‖ₑ from by simp [enorm_eq_nnnorm], mul_assoc, ← mul_add]
      gcongr
      exact ennreal_mul_le_sq _ _
    have h2 : ∫⁻ g in Z.D, ∫⁻ g', ‖β (g⁻¹ * g')‖ₑ * ‖u' g‖ₑ ^ 2 ∂Z.μ ∂Z.μ =
        ∫⁻ g in Z.D, (∫⁻ h, ‖β h‖ₑ ∂Z.μ) * ‖u' g‖ₑ ^ 2 ∂Z.μ := by
      refine lintegral_congr fun g => ?_
      rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top enorm_ne_top), hβ'' g]
    have h1 : ∫⁻ g in Z.D, ∫⁻ g', ‖β (g⁻¹ * g')‖ₑ * ‖u g'‖ₑ ^ 2 ∂Z.μ ∂Z.μ =
        ∫⁻ g in Z.D, (∫⁻ h, ‖β h‖ₑ ∂Z.μ) * ‖u g‖ₑ ^ 2 ∂Z.μ := by
      rw [lintegral_fundamentalDomain_swap Z.fd (fun p => ‖β (p.1⁻¹ * p.2)‖ₑ * ‖u p.2‖ₑ ^ 2) hm1 (fun γ g g' => by
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rw [hu.2.1 γ g'])]
      refine lintegral_congr fun g => ?_
      dsimp only
      rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top enorm_ne_top), hβ' g]
    calc ∫⁻ g in Z.D, ∫⁻ g', ‖F (g, g')‖ₑ ∂Z.μ ∂Z.μ
        ≤ ∫⁻ g in Z.D, ∫⁻ g', (‖β (g⁻¹ * g')‖ₑ * ‖u g'‖ₑ ^ 2 + ‖β (g⁻¹ * g')‖ₑ * ‖u' g‖ₑ ^ 2) ∂Z.μ ∂Z.μ :=
          lintegral_mono fun g => lintegral_mono fun g' => hle g g'
      _ = ∫⁻ g in Z.D, ∫⁻ g', ‖β (g⁻¹ * g')‖ₑ * ‖u g'‖ₑ ^ 2 ∂Z.μ ∂Z.μ +
          ∫⁻ g in Z.D, ∫⁻ g', ‖β (g⁻¹ * g')‖ₑ * ‖u' g‖ₑ ^ 2 ∂Z.μ ∂Z.μ := by
          rw [← lintegral_add_left (hm1.lintegral_prod_right')]
          refine lintegral_congr fun g => ?_
          exact lintegral_add_left (hm1.comp (measurable_const.prodMk measurable_id)) _
      _ < ∞ := by
          rw [h1, h2, lintegral_const_mul _ (hu.1.measurable.enorm.pow_const 2),
            lintegral_const_mul _ (hu'.1.measurable.enorm.pow_const 2)]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hB (l2_fin Z hu), ENNReal.mul_lt_top hB (l2_fin Z hu')⟩
  have hL : ∀ g, Z.R β u g = ∫ h, β (g⁻¹ * h) * u h ∂Z.μ := fun g => by
    unfold Fix.R
    rw [← integral_mul_left_eq_self (fun h => β (g⁻¹ * h) * u h) g]
    simp only [inv_mul_cancel_left]
  have hR : ∀ g, Z.R (fun g => star (β g⁻¹)) u' g = ∫ h, star (β (h⁻¹ * g)) * u' h ∂Z.μ := fun g => by
    unfold Fix.R
    rw [← integral_mul_left_eq_self (fun h => star (β (h⁻¹ * g)) * u' h) g]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have eL : ∫ g in Z.D, star (Z.R β u g) * u' g ∂Z.μ = ∫ g in Z.D, ∫ g', F (g, g') ∂Z.μ ∂Z.μ := by
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [hL g]
    rw [show star (∫ h, β (g⁻¹ * h) * u h ∂Z.μ) = ∫ h, star (β (g⁻¹ * h) * u h) ∂Z.μ from
      (integral_conj (f := fun h => β (g⁻¹ * h) * u h)).symm, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [hFdef, star_mul']
    try ring
  have eR : ∫ g in Z.D, star (u g) * Z.R (fun g => star (β g⁻¹)) u' g ∂Z.μ =
      ∫ g in Z.D, ∫ g', F (g', g) ∂Z.μ ∂Z.μ := by
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [hR g]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [hFdef]
    try ring
  rw [eL, eR]
  exact integral_fundamentalDomain_swap_complex Z.fd F hFm hinv hfin

end ArtinGaloisProofs.SpectralDisintegrationKey
