import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.GlobalProperties
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SobolevRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SizedSliceKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGaloisProofs.SliceClassKernel

section oneK
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem sized_slice_integral_eq_spectralDensity (Z : Fix k r) {Sg T₀ : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ}
    (Mr : ℝ) (hreg : ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder Z Mr Sg T₀ h₀) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {K : ArtinGalois.Pair.Dat k → (GT T₀ r → ℂ) →ₗ[ℂ] ℂ} (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x)
    (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z Sg T₀ h₀ ν₀ K)
    (jS : ℕ) (hjS : (jS : ℝ) ≤ Mr) (hSg : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jS B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ),
        Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν')
    (jA : ℕ) (hjA : (jA : ℝ) ≤ Mr) (hEx : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d)
    (CL : ℝ) (hLB : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k),
      m ≤ r → IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) → ‖lift Sg π F x‖ ≤ CL)
    (hLM : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Continuous F →
      Measurable (lift Sg π F))
    (h : GT T₀ r → ℂ) (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h)
    (Sg' : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ)
    (hU' : Z.Unr Sg') (hI' : Z.InPoincareClosure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)))
    (hSM' : Z.IsWhittakerSpectralMeasure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)) ν d)
    {m : ℕ} (π : Fin m → Form k) (hm : m ≤ r) (G : (Fin m → ℝ) → ℂ) (hG : Continuous G) (hGc : HasCompactSupport G) :
    ∫ x, lift Sg' π G x * d x ∂ν = ∫ x, lift Sg π G x * K x h ∂ν₀ ∧
      Integrable (fun x => lift Sg π G x * K x h) ν₀ := by
  obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hreg.2.2.2.1 jS hjS h hlc hcs
  obtain ⟨L', B', hL', hB', hInH', hLev', hSob', -⟩ := hreg.2.2.2.1 jA hjA h hlc hcs
  obtain ⟨ν₁, d₁, hSM₁⟩ := hEx Sg _ L' B' hreg.2.1 hInH' hL' hLev' hB' hSob'
  obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
  have e1 := hSg Sg' Sg _ L B ν ν₁ d d₁ hU' hreg.2.1 hI' hInH hL hLev hB hSob hSM' hSM₁ m π G hG.measurable ⟨BG, hBG⟩
  obtain ⟨Fc, hFc, hFcx⟩ := lift_cut (r := r) Sg π G (hLM Sg m π G hG) CL (max BG 0)
    (fun t => (hBG t).trans (le_max_left _ _)) (le_max_right _ _) (fun S x hX F hF => hLB Sg m π S x hm hX F hF)
  obtain ⟨hint, hF⟩ := hK h hlc hcs ν₁ d₁ hSM₁
  have e2 := hF Fc hFc
  have a1 : ∫ x, lift Sg π G x * d₁ x ∂ν₁ = ∫ x, Fc x * d₁ x ∂ν₁ :=
    integral_congr_ae (hSM₁.2.2.2.1.mono fun x hx => by dsimp only; rw [hFcx x hx])
  have a2 : ∫ x, Fc x * K x h ∂ν₀ = ∫ x, lift Sg π G x * K x h ∂ν₀ :=
    integral_congr_ae (hX0.mono fun x hx => by dsimp only; rw [hFcx x hx])
  refine ⟨e1.trans (a1.trans (e2.trans a2)), ?_⟩
  obtain ⟨BF, hBF⟩ := hFc.2
  have i1 : Integrable (fun x => Fc x * K x h) ν₀ :=
    hint.bdd_mul hFc.1.aestronglyMeasurable (Filter.Eventually.of_forall hBF)
  exact i1.congr (hX0.mono fun x hx => by simp only; rw [hFcx x hx])
end oneK

section sper
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem sized_slices_identity_integrable_summable (Z : Fix k r) {Sg T₀ : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ}
    (Mr : ℝ) (hreg : ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder Z Mr Sg T₀ h₀) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {K : ArtinGalois.Pair.Dat k → (GT T₀ r → ℂ) →ₗ[ℂ] ℂ} (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum Sg r S x)
    (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z Sg T₀ h₀ ν₀ K)
    (hKm : ∀ f : GT T₀ r → ℂ, IsLocallyConstant f → HasCompactSupport f → Measurable fun x => K x f)
    (jS : ℕ) (hjS : (jS : ℝ) ≤ Mr) (hSg : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jS B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∀ (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ),
        Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) → ∫ x, lift Sg π F x * d x ∂ν = ∫ x, lift Sg' π F x * d' x ∂ν')
    (jA : ℕ) (hjA : (jA : ℝ) ≤ Mr) (hEx : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d)
    (CL : ℝ) (hLB : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k),
      m ≤ r → IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) → ‖lift Sg π F x‖ ≤ CL)
    (hLM : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ), Continuous F →
      Measurable (lift Sg π F))
    (jT : ℕ) (hjT : (jT : ℝ) ≤ Mr) (hTV : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jT B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∫⁻ x, ‖d x‖ₑ ∂ν = ∫⁻ x, ‖d' x‖ₑ ∂ν')
    (hD : ℤ → GT T₀ r → ℂ) (hlc : ∀ j, IsLocallyConstant (hD j)) (hcs : ∀ j, HasCompactSupport (hD j))
    (Sgt : ℤ → Finset (RamanujanSelberg.Pl k)) (νt : ℤ → Measure (ArtinGalois.Pair.Dat k)) (dt : ℤ → ArtinGalois.Pair.Dat k → ℂ)
    (hdata : ∀ j, Z.Unr (Sgt j) ∧ Z.InPoincareClosure (Sgt j) (Z.P fun g => h₀ g * hD j (prT T₀ g)) ∧
      Z.IsWhittakerSpectralMeasure (Sgt j) (Z.P fun g => h₀ g * hD j (prT T₀ g)) (νt j) (dt j))
    (hsum : Summable fun j => (νt j Set.univ).toReal)
    {m : ℕ} (π : Fin m → Form k) (hm : m ≤ r) (G : (Fin m → ℝ) → ℂ) (hG : Continuous G) (hGc : HasCompactSupport G) :
    (∀ j, ∫ x, lift (Sgt j) π G x * dt j x ∂νt j = ∫ x, lift Sg π G x * K x (hD j) ∂ν₀) ∧
    (∀ j, Integrable (fun x => lift Sg π G x * K x (hD j)) ν₀) ∧
    Summable fun j => ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ := by
  have one := fun j => sized_slice_integral_eq_spectralDensity Z Mr hreg hX0 hK jS hjS hSg jA hjA hEx CL hLB hLM (hD j) (hlc j) (hcs j) (Sgt j) (νt j) (dt j)
    (hdata j).1 (hdata j).2.1 (hdata j).2.2 π hm G hG hGc
  refine ⟨fun j => (one j).1, fun j => (one j).2, ?_⟩
  obtain ⟨BG, hBG⟩ := hG.bounded_above_of_compact_support hGc
  set Cb : ℝ := (max BG 0 + 1) * CL with hCb
  have hlb : ∀ᵐ x ∂ν₀, ‖lift Sg π G x‖ ≤ Cb := hX0.mono fun x hx =>
    lift_bound (r := r) Sg π G CL (max BG 0) (fun t => (hBG t).trans (le_max_left _ _)) (le_max_right _ _)
      (fun S x hX F hF => hLB Sg m π S x hm hX F hF) x hx
  have bound : ∀ j, ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ ≤ |Cb| * (νt j Set.univ).toReal := by
    intro j
    obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hreg.2.2.2.1 jA hjA (hD j) (hlc j) (hcs j)
    obtain ⟨ν₁, d₁, hSM₁⟩ := hEx Sg _ L B hreg.2.1 hInH hL hLev hB hSob
    obtain ⟨hint, hFK⟩ := hK (hD j) (hlc j) (hcs j) ν₁ d₁ hSM₁
    haveI : IsFiniteMeasure ν₁ := hSM₁.1
    have t1 : ∫ x, ‖K x (hD j)‖ ∂ν₀ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ :=
      integral_norm_density_le hSM₁.2.1 hSM₁.2.2.1 (hKm _ (hlc j) (hcs j)) hFK
    obtain ⟨L', B', hL', hB', hInH', hLev', hSob', -⟩ := hreg.2.2.2.1 jT hjT (hD j) (hlc j) (hcs j)
    have t2 := hTV Sg (Sgt j) _ L' B' ν₁ (νt j) d₁ (dt j) hreg.2.1 (hdata j).1 hInH' (hdata j).2.1 hL' hLev' hB'
      hSob' hSM₁ (hdata j).2.2
    haveI : IsFiniteMeasure (νt j) := (hdata j).2.2.1
    have i1 : Integrable (fun x => ‖d₁ x‖) ν₁ := Integrable.of_bound (μ := ν₁) hSM₁.2.1.norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hSM₁.2.2.1 x)
    have i2 : Integrable (fun x => ‖dt j x‖) (νt j) :=
      Integrable.of_bound (μ := νt j) (hdata j).2.2.2.1.norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact (hdata j).2.2.2.2.1 x)
    have t3 : ∫ x, ‖d₁ x‖ ∂ν₁ = ∫ x, ‖dt j x‖ ∂νt j := by
      rw [integral_norm_eq_lintegral_enorm hSM₁.2.1.aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm (hdata j).2.2.2.1.aestronglyMeasurable, t2]
    have t4 : ∫ x, ‖dt j x‖ ∂νt j ≤ (νt j Set.univ).toReal := by
      calc ∫ x, ‖dt j x‖ ∂νt j ≤ ∫ x, (1 : ℝ) ∂νt j :=
            integral_mono i2 (integrable_const 1) fun x => (hdata j).2.2.2.2.1 x
        _ = (νt j Set.univ).toReal := by simp [measureReal_def]
    have t5 : ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ ≤ ∫ x, |Cb| * ‖K x (hD j)‖ ∂ν₀ := by
      refine integral_mono_ae (one j).2.norm (hint.norm.const_mul _) ?_
      filter_upwards [hlb] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (norm_nonneg _)
    rw [integral_const_mul] at t5
    calc ∫ x, ‖lift Sg π G x * K x (hD j)‖ ∂ν₀ ≤ |Cb| * ∫ x, ‖K x (hD j)‖ ∂ν₀ := t5
      _ ≤ |Cb| * (νt j Set.univ).toReal :=
          mul_le_mul_of_nonneg_left (t1.trans (t3.trans_le t4)) (abs_nonneg _)
  exact Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) bound (hsum.mul_left _)
end sper

section tvk
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem totalVariation_kernel_le_mass (Z : Fix k r) {Sg T₀ : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ}
    (Mr : ℝ) (hreg : ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder Z Mr Sg T₀ h₀) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {K : ArtinGalois.Pair.Dat k → (GT T₀ r → ℂ) →ₗ[ℂ] ℂ} (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z Sg T₀ h₀ ν₀ K)
    (hKm : ∀ f : GT T₀ r → ℂ, IsLocallyConstant f → HasCompactSupport f → Measurable fun x => K x f)
    (jA : ℕ) (hjA : (jA : ℝ) ≤ Mr) (hEx : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d)
    (jT : ℕ) (hjT : (jT : ℝ) ≤ Mr) (hTV : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jT B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∫⁻ x, ‖d x‖ₑ ∂ν = ∫⁻ x, ‖d' x‖ₑ ∂ν')
    (h : GT T₀ r → ℂ) (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h)
    (Sg' : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ)
    (hU' : Z.Unr Sg') (hI' : Z.InPoincareClosure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)))
    (hSM' : Z.IsWhittakerSpectralMeasure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)) ν d) :
    Integrable (fun x => K x h) ν₀ ∧ ∫ x, ‖K x h‖ ∂ν₀ ≤ (ν Set.univ).toReal := by
  obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hreg.2.2.2.1 jA hjA h hlc hcs
  obtain ⟨ν₁, d₁, hSM₁⟩ := hEx Sg _ L B hreg.2.1 hInH hL hLev hB hSob
  obtain ⟨hint, hFK⟩ := hK h hlc hcs ν₁ d₁ hSM₁
  haveI : IsFiniteMeasure ν₁ := hSM₁.1
  have t1 : ∫ x, ‖K x h‖ ∂ν₀ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ := integral_norm_density_le hSM₁.2.1 hSM₁.2.2.1 (hKm _ hlc hcs) hFK
  obtain ⟨L', B', hL', hB', hInH', hLev', hSob', -⟩ := hreg.2.2.2.1 jT hjT h hlc hcs
  have t2 := hTV Sg Sg' _ L' B' ν₁ ν d₁ d hreg.2.1 hU' hInH' hI' hL' hLev' hB' hSob' hSM₁ hSM'
  haveI : IsFiniteMeasure ν := hSM'.1
  have i2 : Integrable (fun x => ‖d x‖) ν :=
    Integrable.of_bound (μ := ν) hSM'.2.1.norm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hSM'.2.2.1 x)
  have t3 : ∫ x, ‖d₁ x‖ ∂ν₁ = ∫ x, ‖d x‖ ∂ν := by
    rw [integral_norm_eq_lintegral_enorm hSM₁.2.1.aestronglyMeasurable,
      integral_norm_eq_lintegral_enorm hSM'.2.1.aestronglyMeasurable, t2]
  have t4 : ∫ x, ‖d x‖ ∂ν ≤ (ν Set.univ).toReal := by
    calc ∫ x, ‖d x‖ ∂ν ≤ ∫ x, (1 : ℝ) ∂ν := integral_mono i2 (integrable_const 1) fun x => hSM'.2.2.1 x
      _ = (ν Set.univ).toReal := by simp [measureReal_def]
  exact ⟨hint, t1.trans (t3.trans_le t4)⟩
end tvk

section spunz
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}


theorem sized_slicePeriodAtClass_of_factorisation {r' : ℕ} (g : GlobalChoices k) (Gf : GlobalRankProperties (g.Z (r' + 1))) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ)
    (c : Cf (base T) (r' + 1)) {P : Finset (places k).V} {v : (places k).V} (hv : v ∈ P) {u : ValuationSlice k}
    (hu : ∀ w ∈ u.support, w ∈ P) (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k))
    (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ)
    (hsl : ∀ t, (g.Z (r' + 1)).Unr (Sg t) ∧ (g.Z (r' + 1)).InPoincareClosure (Sg t) ((g.Z (r' + 1)).P (slice g N (r' + 1) Φ M t)) ∧
      (g.Z (r' + 1)).IsWhittakerSpectralMeasure (Sg t) ((g.Z (r' + 1)).P (slice g N (r' + 1) Φ M t)) (ν t) (d t))
    (hsum : ∑' t : {t : ValuationSlice k // ∀ v ∈ t.support, v ∈ P}, ν t.1 Set.univ < ⊤)
    {T₀ : Finset (RamanujanSelberg.Pl k)} (h₀ : RamanujanSelberg.G k (r' + 1) → ℂ) (hD : ℤ → GT T₀ (r' + 1) → ℂ)
    (hprod : ∀ j, slice g N (r' + 1) Φ M (u + Finsupp.single v j) = fun a => h₀ a * hD j (prT T₀ a))
    (hlc : ∀ j, IsLocallyConstant (hD j)) (hcs : ∀ j, HasCompactSupport (hD j))
    {S₀ : Finset (RamanujanSelberg.Pl k)} (hreg : ArtinGalois.AutomorphicHeckeAnalysis.BoundedSobolevRegularity.IsRegularPartBoundedSobolevOrder (g.Z (r' + 1)) M S₀ T₀ h₀)
    (hjS : (Gf.jS : ℝ) ≤ M) (hjA : (Gf.jA : ℝ) ≤ M) (hjT : (Gf.jT : ℝ) ≤ M) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {Kx : ArtinGalois.Pair.Dat k → (GT T₀ (r' + 1) → ℂ) →ₗ[ℂ] ℂ} (hX0 : ∀ᵐ x ∂ν₀, ∃ S, IsDatumOfIsobaricSum S₀ (r' + 1) S x)
    (hKm : ∀ f : GT T₀ (r' + 1) → ℂ, IsLocallyConstant f → HasCompactSupport f → Measurable fun x => Kx x f)
    (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity (g.Z (r' + 1)) S₀ T₀ h₀ ν₀ Kx) :
    SlicePeriodAtClass c v u Sg ν d S₀ ν₀ (fun j x => Kx x (hD j)) ∧
      ∀ᵐ x ∂ν₀, Summable fun j => ‖Kx x (hD j)‖ := by
  have hdata : ∀ j, (g.Z (r' + 1)).Unr (Sg (u + Finsupp.single v j)) ∧
      (g.Z (r' + 1)).InPoincareClosure (Sg (u + Finsupp.single v j)) ((g.Z (r' + 1)).P fun a => h₀ a * hD j (prT T₀ a)) ∧
      (g.Z (r' + 1)).IsWhittakerSpectralMeasure (Sg (u + Finsupp.single v j)) ((g.Z (r' + 1)).P fun a => h₀ a * hD j (prT T₀ a))
        (ν (u + Finsupp.single v j)) (d (u + Finsupp.single v j)) := by
    intro j
    have := hsl (u + Finsupp.single v j)
    rw [hprod j] at this
    exact this
  have hfs := fiber_summable hv hu ν hsum
  have hm : c.1.val ≤ r' + 1 := Nat.lt_succ_iff.mp c.1.isLt
  refine ⟨fun G hG hGc => sized_slices_identity_integrable_summable (g.Z (r' + 1)) M hreg hX0 hK hKm Gf.jS hjS Gf.hSg Gf.jA hjA
    (fun Sg w L B hU hI hL hLev hB hSob => (Gf.uniformSliceProperty Sg w L B hU hI hL hLev hB hSob).1.imp fun ν hν => hν.imp fun d hd => hd.1)
    Gf.CL Gf.hLB Gf.hLM Gf.jT hjT Gf.hTV hD hlc hcs (fun j => Sg (u + Finsupp.single v j))
    (fun j => ν (u + Finsupp.single v j)) (fun j => d (u + Finsupp.single v j)) hdata hfs c.2.1 hm G hG hGc, ?_⟩
  have hb : ∀ j, Integrable (fun x => Kx x (hD j)) ν₀ ∧ ∫ x, ‖Kx x (hD j)‖ ∂ν₀ ≤ (ν (u + Finsupp.single v j) Set.univ).toReal :=
    fun j => totalVariation_kernel_le_mass (g.Z (r' + 1)) M hreg hK hKm Gf.jA hjA
      (fun Sg w L B hU hI hL hLev hB hSob => (Gf.uniformSliceProperty Sg w L B hU hI hL hLev hB hSob).1.imp fun ν hν => hν.imp fun d hd => hd.1)
      Gf.jT hjT Gf.hTV (hD j) (hlc j) (hcs j) _ _ _ (hdata j).1 (hdata j).2.1 (hdata j).2.2
  exact ae_summable_of (fun j x => Kx x (hD j)) (fun j => (hb j).1)
    (Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => (hb j).2) hfs)
end spunz

end ArtinGaloisProofs.SizedSliceKernel
