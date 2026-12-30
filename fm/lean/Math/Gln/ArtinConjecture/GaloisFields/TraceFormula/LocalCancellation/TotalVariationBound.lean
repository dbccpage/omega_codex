import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.LocalSeriesSum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section tvk
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem tvK (Z : Fix k r) {Sg T₀ : Finset (RamanujanSelberg.Pl k)} {h₀ : RamanujanSelberg.G k r → ℂ}
    (hreg : ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.IsRegularSliceOffPlace Z Sg T₀ h₀) {ν₀ : Measure (ArtinGalois.Pair.Dat k)}
    {K : ArtinGalois.Pair.Dat k → (GT T₀ r → ℂ) →ₗ[ℂ] ℂ} (hK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z Sg T₀ h₀ ν₀ K)
    (hKm : ∀ f : GT T₀ r → ℂ, IsLocallyConstant f → HasCompactSupport f → Measurable fun x => K x f)
    (jA : ℕ) (hEx : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w → ∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d)
    (jT : ℕ) (hTV : ∀ (Sg Sg' : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (ν ν' : Measure (ArtinGalois.Pair.Dat k))
      (d d' : ArtinGalois.Pair.Dat k → ℂ), Z.Unr Sg → Z.Unr Sg' → Z.InPoincareClosure Sg w → Z.InPoincareClosure Sg' w → 0 < L → Lev L w → 0 ≤ B →
      Z.Sob jT B w → Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg' w ν' d' → ∫⁻ x, ‖d x‖ₑ ∂ν = ∫⁻ x, ‖d' x‖ₑ ∂ν')
    (h : GT T₀ r → ℂ) (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h)
    (Sg' : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ)
    (hU' : Z.Unr Sg') (hI' : Z.InPoincareClosure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)))
    (hSM' : Z.IsWhittakerSpectralMeasure Sg' (Z.P fun g => h₀ g * h (prT T₀ g)) ν d) :
    Integrable (fun x => K x h) ν₀ ∧ ∫ x, ‖K x h‖ ∂ν₀ ≤ (ν Set.univ).toReal := by
  obtain ⟨L, B, hL, hB, hInH, hLev, hSob, -⟩ := hreg.2.2.2.1 jA h hlc hcs
  obtain ⟨ν₁, d₁, hSM₁⟩ := hEx Sg _ L B hreg.2.1 hInH hL hLev hB hSob
  obtain ⟨hint, hFK⟩ := hK h hlc hcs ν₁ d₁ hSM₁
  haveI : IsFiniteMeasure ν₁ := hSM₁.1
  have t1 : ∫ x, ‖K x h‖ ∂ν₀ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ := integral_norm_density_le hSM₁.2.1 hSM₁.2.2.1 (hKm _ hlc hcs) hFK
  obtain ⟨L', B', hL', hB', hInH', hLev', hSob', -⟩ := hreg.2.2.2.1 jT h hlc hcs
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

theorem ae_summable_of {X : Type} [MeasurableSpace X] {ν : Measure X} (f : ℤ → X → ℂ)
    (hi : ∀ j, Integrable (f j) ν) (hs : Summable fun j => ∫ x, ‖f j x‖ ∂ν) :
    ∀ᵐ x ∂ν, Summable fun j => ‖f j x‖ := by
  have h1 : ∫⁻ x, ∑' j, ‖f j x‖ₑ ∂ν = ∑' j, ∫⁻ x, ‖f j x‖ₑ ∂ν :=
    lintegral_tsum fun j => (hi j).1.enorm
  have h2 : ∀ j, ∫⁻ x, ‖f j x‖ₑ ∂ν = ENNReal.ofReal (∫ x, ‖f j x‖ ∂ν) := fun j =>
    (ofReal_integral_norm_eq_lintegral_enorm (hi j)).symm
  have h3 : ∑' j, ∫⁻ x, ‖f j x‖ₑ ∂ν ≠ ⊤ := by
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun x => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have h4 : ∀ᵐ x ∂ν, ∑' j, ‖f j x‖ₑ < ⊤ := by
    refine ae_lt_top' (AEMeasurable.ennreal_tsum fun j => (hi j).1.enorm) ?_
    rw [h1]; exact h3
  filter_upwards [h4] with x hx
  have : ∑' j, (‖f j x‖₊ : ENNReal) ≠ ⊤ := by simpa [enorm] using hx.ne
  have h5 := ENNReal.tsum_coe_ne_top_iff_summable.mp this
  simpa using NNReal.summable_coe.mpr h5
end tvk

section zero
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem P_zero (Z : Fix k r) : (Z.P fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext g
  unfold Fix.P
  simp

theorem der_zero (l : List (LieAlgebraBasisIndex k r)) : der l (fun _ : RamanujanSelberg.G k r => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l fun _ => (0 : ℂ)) = fun _ => 0
    rw [ih]
    funext g
    unfold RamanujanSelberg.lie
    simp

theorem hecke_zero (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun _ : RamanujanSelberg.G k r => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    funext g
    unfold RamanujanSelberg.hecke
    simp

theorem integral_spectralData_zero (Z : Fix k r) (jA : ℕ) (CA : ℝ) (uniformSliceProperty : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w →
      (∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d ∧ ν Set.univ ≤ ENNReal.ofReal (CA * L ^ CA * B)) ∧
      ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : ArtinGalois.Pair.Dat k → ℂ, Measurable F →
        (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν')
    (Sg : Finset (RamanujanSelberg.Pl k)) (hU : Z.Unr Sg) (hI : Z.InPoincareClosure Sg (fun _ => 0)) (ν : Measure (ArtinGalois.Pair.Dat k))
    (d : ArtinGalois.Pair.Dat k → ℂ) (hSM : Z.IsWhittakerSpectralMeasure Sg (fun _ => 0) ν d) (F : ArtinGalois.Pair.Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) :
    ∫ x, F x * d x ∂ν = 0 := by
  have hLev : Lev 1 (fun _ : RamanujanSelberg.G k r => (0 : ℂ)) := fun _ _ _ _ => rfl
  have hSob : Z.Sob jA 0 (fun _ => (0 : ℂ)) := by
    intro l _
    rw [der_zero]
    refine ⟨continuous_const, by simp, fun _ a g => ?_⟩
    exact differentiableAt_const _
  have h0 : Z.IsWhittakerSpectralMeasure Sg (fun _ => 0) 0 (fun _ => 0) := by
    refine ⟨inferInstance, measurable_const, fun _ => by simp, by simp, fun l _ => ⟨integrable_zero_measure, ?_⟩⟩
    rw [hecke_zero]
    unfold Fix.WhittakerCoefficientAt
    simp
  have := (uniformSliceProperty Sg _ 1 0 hU hI one_pos hLev le_rfl hSob).2 ν d 0 (fun _ => 0) hSM h0 F hF.1 hF.2
  rw [this]
  simp
end zero

end ArtinGaloisProofs.SliceClassKernel
