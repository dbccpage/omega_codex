import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.HeckeBoundedKey
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

theorem cs {X : Type} [MeasurableSpace X] (μ : Measure X) (b g : X → ℝ≥0∞) (hb : Measurable b) (hg : Measurable g) :
    (∫⁻ x, b x * g x ∂μ) ^ (2 : ℝ) ≤ (∫⁻ x, b x ∂μ) * ∫⁻ x, b x * g x ^ (2 : ℝ) ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    ((hb.pow_const (1 / 2 : ℝ)).aemeasurable) (((hb.pow_const (1 / 2 : ℝ)).mul hg).aemeasurable)
  have e2 : ∀ x, (b x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = b x := by
    intro x; rw [← ENNReal.rpow_mul]; norm_num
  have e1 : ∀ x, b x ^ (1 / 2 : ℝ) * (b x ^ (1 / 2 : ℝ) * g x) = b x * g x := by
    intro x
    rw [← mul_assoc, ← pow_two, ← ENNReal.rpow_natCast, Nat.cast_ofNat, e2]
  have e3 : ∀ x, (b x ^ (1 / 2 : ℝ) * g x) ^ (2 : ℝ) = b x * g x ^ (2 : ℝ) := by
    intro x; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  calc (∫⁻ x, b x * g x ∂μ) ^ (2 : ℝ)
      ≤ ((∫⁻ x, b x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x * g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = (∫⁻ x, b x ∂μ) * ∫⁻ x, b x * g x ^ (2 : ℝ) ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance lcG : LocallyCompactSpace (RamanujanSelberg.G k r) := by
  obtain ⟨e, -⟩ := RamanujanSelberg.exists_adelicModelComparison k r
  exact e.toHomeomorph.isClosedEmbedding.locallyCompactSpace


section tc
variable [IsTotallyComplex k]

theorem R_bound (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) (hβ : IsAdelicTestFunction₂ Sg β) (u : RamanujanSelberg.G k r → ℂ)
    (hu : Z.L2 Sg u) :
    eLpNorm (Z.R β u) 2 (Z.μ.restrict Z.D) ≤ (∫⁻ h, ‖β h‖ₑ ∂Z.μ) * eLpNorm u 2 (Z.μ.restrict Z.D) := by
  have := Z.h
  have hβc : Continuous β := (hβ.1 []).1
  have hβs : HasCompactSupport β := hβ.2.2.1
  set B := ∫⁻ h, ‖β h‖ₑ ∂Z.μ with hB
  have hBt : B ≠ ⊤ := ((hβc.integrable_of_hasCompactSupport hβs).2).ne
  have hbm : Measurable fun h => ‖β h‖ₑ := hβc.enorm.measurable
  set N := ∫⁻ x in Z.D, ‖u x‖ₑ ^ (2 : ℝ) ∂Z.μ with hN
  have P2 : ∀ x, ‖Z.R β u x‖ₑ ^ (2 : ℝ) ≤ B * ∫⁻ h, ‖β h‖ₑ * ‖u (x * h)‖ₑ ^ (2 : ℝ) ∂Z.μ := by
    intro x
    have P1 : ‖Z.R β u x‖ₑ ≤ ∫⁻ h, ‖β h‖ₑ * ‖u (x * h)‖ₑ ∂Z.μ :=
      (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun h => enorm_mul _ _))
    exact (ENNReal.rpow_le_rpow P1 (by norm_num)).trans
      (cs Z.μ _ _ hbm (hu.1.comp (continuous_mul_left x)).enorm.measurable)
  have hsc : SecondCountableTopology (RamanujanSelberg.G k r) := by
    first | exact RamanujanSelberg.GlobalConverseIntegrability.instSecondCountableTopologyG | infer_instance
  have hlc : LocallyCompactSpace (RamanujanSelberg.G k r) := lcG
  have hσc : SigmaCompactSpace (RamanujanSelberg.G k r) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hσf : SigmaFinite Z.μ := by
    first | exact SigmaFinite.of_isFiniteMeasureOnCompacts _ | exact Measure.IsHaarMeasure.sigmaFinite _
  have hsf : SFinite Z.μ := instSFiniteOfSigmaFinite
  have hsfD : SFinite (Z.μ.restrict Z.D) := instSFiniteRestrict _
  have hse : SecondCountableTopologyEither (RamanujanSelberg.G k r) (RamanujanSelberg.G k r) := ⟨Or.inl hsc⟩
  have hom : OpensMeasurableSpace (RamanujanSelberg.G k r) := inferInstance
  have hom2 : @OpensMeasurableSpace (RamanujanSelberg.G k r × RamanujanSelberg.G k r) _ Prod.instMeasurableSpace := Prod.opensMeasurableSpace
  have hRm : AEStronglyMeasurable (Z.R β u) (Z.μ.restrict Z.D) :=
    (StronglyMeasurable.integral_prod_right' (ν := Z.μ) (f := fun p : RamanujanSelberg.G k r × RamanujanSelberg.G k r => β p.2 * u (p.1 * p.2))
      ((hβc.comp continuous_snd).mul (hu.1.comp continuous_mul)).measurable.stronglyMeasurable).aestronglyMeasurable
  have hum : AEStronglyMeasurable u (Z.μ.restrict Z.D) := hu.1.measurable.stronglyMeasurable.aestronglyMeasurable
  have P3 : ∫⁻ x in Z.D, ∫⁻ h, ‖β h‖ₑ * ‖u (x * h)‖ₑ ^ (2 : ℝ) ∂Z.μ ∂Z.μ = B * N := by
    rw [lintegral_lintegral_swap]
    · have e : ∀ h, ∫⁻ x in Z.D, ‖β h‖ₑ * ‖u (x * h)‖ₑ ^ (2 : ℝ) ∂Z.μ = ‖β h‖ₑ * N := by
        intro h
        rw [lintegral_const_mul' _ _ enorm_ne_top, hN]
        congr 1
        exact lint_mul_right Z (fun x => ‖u x‖ₑ ^ (2 : ℝ)) (fun γ x => by simp only [hu.2.1]) h
      simp only [e]
      rw [lintegral_mul_const _ hbm]
    · exact ((hbm.comp measurable_snd).mul
        ((hu.1.comp continuous_mul).enorm.measurable.pow_const _)).aemeasurable
  have P4 : ∫⁻ x in Z.D, ‖Z.R β u x‖ₑ ^ (2 : ℝ) ∂Z.μ ≤ B * (B * N) := by
    calc ∫⁻ x in Z.D, ‖Z.R β u x‖ₑ ^ (2 : ℝ) ∂Z.μ
        ≤ ∫⁻ x in Z.D, B * ∫⁻ h, ‖β h‖ₑ * ‖u (x * h)‖ₑ ^ (2 : ℝ) ∂Z.μ ∂Z.μ := lintegral_mono P2
      _ = B * (B * N) := by rw [lintegral_const_mul' _ _ hBt, P3]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hRm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hum]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  calc (∫⁻ x in Z.D, ‖Z.R β u x‖ₑ ^ (2 : ℝ) ∂Z.μ) ^ (1 / (2 : ℝ))
      ≤ (B * (B * N)) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow P4 (by norm_num)
    _ = B * N ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
          ← pow_two, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul]
        norm_num

theorem R_add (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (β : RamanujanSelberg.G k r → ℂ) (hβ : IsAdelicTestFunction₂ Sg β) (u u' : RamanujanSelberg.G k r → ℂ)
    (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u') : Z.R β (u + u') = Z.R β u + Z.R β u' := by
  have := Z.h
  have hβc : Continuous β := (hβ.1 []).1
  have hβs : HasCompactSupport β := hβ.2.2.1
  funext x
  simp only [Fix.R, Pi.add_apply, mul_add]
  exact integral_add ((hβc.mul (hu.1.comp (continuous_mul_left x))).integrable_of_hasCompactSupport hβs.mul_right)
    ((hβc.mul (hu'.1.comp (continuous_mul_left x))).integrable_of_hasCompactSupport hβs.mul_right)

end tc

theorem R_smul (Z : Fix k r) (β : RamanujanSelberg.G k r → ℂ) (a : ℂ) (u : RamanujanSelberg.G k r → ℂ) : Z.R β (a • u) = a • Z.R β u := by
  funext x
  simp only [Fix.R, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext h; ring

theorem fnR : ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements.FnR := by
  intro hSat hSp hK hA k _ _ _ r Z hr Sg β hβ
  have hF : ∀ u, Z.L2 Sg u → Z.L2 Sg (Z.R β u) := fun u hu => (hA k r Z hr Sg u hu).1 β hβ
  have := Z.h
  have hBt : (∫⁻ h, ‖β h‖ₑ ∂Z.μ) ≠ ⊤ :=
    ((((hβ.1 []).1 : Continuous β).integrable_of_hasCompactSupport hβ.2.2.1).2).ne
  obtain ⟨T, hT⟩ := ext_op Z Sg (Z.R β) hF (fun u u' hu hu' => R_add Z Sg β hβ u u' hu hu')
    (fun a u _ => R_smul Z β a u) _ ENNReal.toReal_nonneg
    (fun u hu => by rw [ENNReal.ofReal_toReal hBt]; exact R_bound Z Sg β hβ u hu)
  exact ⟨T, fun u hu hv => hT u hu⟩

end ArtinGaloisProofs.ClosedSpanOperatorsKey
