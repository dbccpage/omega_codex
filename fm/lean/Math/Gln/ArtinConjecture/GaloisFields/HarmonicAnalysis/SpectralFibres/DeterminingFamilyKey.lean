import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.FibreGrowthKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField MeasureTheory Filter Topology Set Complex
open scoped Classical Pointwise ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothingAdjointKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.Kf ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily

theorem det_family (X : Type) [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    ∃ P : Finset ℕ → Set X, (∀ s, MeasurableSet (P s)) ∧ ∀ (ν : Measure X) (h : X → ℂ), Integrable h ν →
      (∀ s, ∫ x in P s, h x ∂ν = 0) → h =ᵐ[ν] 0 := by
  obtain ⟨f, hf⟩ := (MeasurableSpace.countable_countableGeneratingSet (α := X)).exists_eq_range
    MeasurableSpace.nonempty_countableGeneratingSet
  have hfm : ∀ i, MeasurableSet (f i) := fun i => by
    have : f i ∈ MeasurableSpace.countableGeneratingSet X := by rw [hf]; exact ⟨i, rfl⟩
    exact MeasurableSpace.measurableSet_countableGeneratingSet this
  refine ⟨fun s => ⋂ i ∈ s, f i, fun s => Finset.measurableSet_biInter s fun i _ => hfm i, fun ν h hh h0 => ?_⟩
  refine hh.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => ?_
  have hpi : IsPiSystem (Set.range fun s : Finset ℕ => ⋂ i ∈ s, f i) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ∪ t, by ext x; simp only [Set.mem_iInter, Finset.mem_union, Set.mem_inter_iff, or_imp, forall_and]⟩
  have hgen : (inferInstance : MeasurableSpace X) =
      MeasurableSpace.generateFrom (Set.range fun s : Finset ℕ => ⋂ i ∈ s, f i) := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X), hf]
      refine MeasurableSpace.generateFrom_le fun t ht => ?_
      obtain ⟨i, rfl⟩ := ht
      exact MeasurableSpace.measurableSet_generateFrom ⟨{i}, by simp⟩
    · refine MeasurableSpace.generateFrom_le fun t ht => ?_
      obtain ⟨s, rfl⟩ := ht
      exact Finset.measurableSet_biInter s fun i _ => hfm i
  have huniv : ∫ x, h x ∂ν = 0 := by simpa using h0 ∅
  refine MeasurableSpace.induction_on_inter (C := fun t _ => ∫ x in t, h x ∂ν = 0) hgen hpi ?_ ?_ ?_ ?_ A hA
  · simp
  · rintro _ ⟨s, rfl⟩; exact h0 s
  · intro t ht h1
    rw [setIntegral_compl ht hh, huniv, h1, sub_zero]
  · intro g hdisj hgm hg
    rw [integral_iUnion hgm hdisj hh.integrableOn]
    simp [hg]

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem cont_eq (Z : Fix k r) {F₁ F₂ : RamanujanSelberg.G k r → ℂ} (h1 : Continuous F₁) (h2 : Continuous F₂)
    (a1 : ∀ (a : RationalGeneralLinear k r) g, F₁ (a.1 * g) = F₁ g) (a2 : ∀ (a : RationalGeneralLinear k r) g, F₂ (a.1 * g) = F₂ g)
    (h : F₁ =ᵐ[Z.μ.restrict Z.D] F₂) : F₁ = F₂ := by
  haveI := Z.h
  haveI := rationalPoints_countable (k := k) (r := r)
  obtain ⟨i1, i2⟩ := ArtinGaloisProofs.AutomorphicKernelBound.smul_inst (Γ := RationalGeneralLinear k r) (μ := Z.μ)
  set O := {g | F₁ g ≠ F₂ g} with hO
  have hOo : IsOpen O := isOpen_ne_fun h1 h2
  have hOD : Z.μ (O ∩ Z.D) = 0 := by
    rw [← Measure.restrict_apply hOo.measurableSet]
    exact ae_iff.1 h
  have hinv : ∀ γ : RationalGeneralLinear k r, γ • O = O := by
    intro γ; ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [hO, Set.mem_setOf_eq]
    rw [show γ⁻¹ • x = (γ⁻¹ : RationalGeneralLinear k r).1 * x from rfl, a1, a2]
  have h0 : Z.μ O = 0 := Z.fd.measure_zero_of_invariant O hinv hOD
  have he : O = ∅ := (hOo.measure_eq_zero_iff Z.μ).1 h0
  funext g
  by_contra hne
  have : g ∈ O := hne
  rw [he] at this; exact this

theorem fubini_integral_smoothing_comm [IsTotallyComplex k] {X : Type} [MeasurableSpace X] (Z : Fix k r) (ν : Measure X) [IsFiniteMeasure ν]
    (f : X → RamanujanSelberg.G k r → ℂ) (hf : Measurable (Function.uncurry f))
    (hloc : ∀ K : Set (RamanujanSelberg.G k r), IsCompact K → ∫⁻ x in K, ∫⁻ p, ‖f p x‖ₑ ∂ν ∂Z.μ < ∞)
    (β : RamanujanSelberg.G k r → ℂ) (hβ : Continuous β) (hβs : HasCompactSupport β) (ψ : X → ℂ) (hψ : IsBoundedMeasurable₃ ψ) (g : RamanujanSelberg.G k r) :
    Integrable (fun p => ψ p * Z.R β (f p) g) ν ∧
      ∫ p, ψ p * Z.R β (f p) g ∂ν = Z.R β (fun x => ∫ p, ψ p * f p x ∂ν) g := by
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI : SigmaFinite Z.μ := inferInstance
  obtain ⟨Bψ, hBψ⟩ := hψ.2
  obtain ⟨Bβ, hBβ⟩ := hβ.bounded_above_of_compact_support hβs
  set Fp : X × RamanujanSelberg.G k r → ℂ := fun q => ψ q.1 * (β q.2 * f q.1 (g * q.2)) with hFp
  have hfm : Measurable fun q : X × RamanujanSelberg.G k r => f q.1 (g * q.2) :=
    hf.comp (measurable_fst.prodMk ((measurable_const_mul g).comp measurable_snd))
  have hFm : Measurable Fp := (hψ.1.comp measurable_fst).mul ((hβ.measurable.comp measurable_snd).mul hfm)
  have hK : IsCompact ((fun x => g⁻¹ * x) ⁻¹' tsupport β) :=
    (Homeomorph.mulLeft g⁻¹).isCompact_preimage.2 hβs
  have hint : Integrable Fp (ν.prod Z.μ) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    show ∫⁻ q, ‖Fp q‖ₑ ∂(ν.prod Z.μ) < ∞
    rw [lintegral_prod_symm _ hFm.enorm.aemeasurable]
    have hb : ∀ h, ∫⁻ p, ‖Fp (p, h)‖ₑ ∂ν ≤ ENNReal.ofReal (Bψ * Bβ) *
        (tsupport β).indicator (fun h => ∫⁻ p, ‖f p (g * h)‖ₑ ∂ν) h := by
      intro h
      by_cases hh : h ∈ tsupport β
      · rw [Set.indicator_of_mem hh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun p => ?_
        simp only [hFp, enorm_mul]
        rw [← mul_assoc]
        gcongr
        rw [ENNReal.ofReal_mul' ((norm_nonneg _).trans (hBβ h))]
        gcongr
        · rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hBψ p)
        · rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hBβ h)
      · have : β h = 0 := image_eq_zero_of_notMem_tsupport hh
        simp [hFp, this]
    calc ∫⁻ h, ∫⁻ p, ‖Fp (p, h)‖ₑ ∂ν ∂Z.μ
        ≤ ∫⁻ h, ENNReal.ofReal (Bψ * Bβ) * (tsupport β).indicator (fun h => ∫⁻ p, ‖f p (g * h)‖ₑ ∂ν) h ∂Z.μ :=
          lintegral_mono hb
      _ = ENNReal.ofReal (Bψ * Bβ) * ∫⁻ h in tsupport β, ∫⁻ p, ‖f p (g * h)‖ₑ ∂ν ∂Z.μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (isClosed_tsupport β).measurableSet]
      _ ≤ ENNReal.ofReal (Bψ * Bβ) * ∫⁻ x in (fun x => g⁻¹ * x) ⁻¹' tsupport β, ∫⁻ p, ‖f p x‖ₑ ∂ν ∂Z.μ := by
          exact mul_le_mul' le_rfl (lint_left_le Z (fun x => ∫⁻ p, ‖f p x‖ₑ ∂ν) g (tsupport β)
            ((fun x => g⁻¹ * x) ⁻¹' tsupport β) fun h hh => by simpa using hh)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hloc _ hK)
  have e1 : ∀ p, ψ p * Z.R β (f p) g = ∫ h, Fp (p, h) ∂Z.μ := fun p => by
    unfold Fix.R; rw [← integral_const_mul]
  refine ⟨?_, ?_⟩
  · simp_rw [e1]; exact hint.integral_prod_left
  · simp_rw [e1]
    rw [integral_integral_swap (f := fun p h => Fp (p, h)) hint]
    unfold Fix.R
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [hFp]
    rw [← integral_const_mul]
    congr 1; funext p; ring

end ArtinGaloisProofs.SmoothingAdjointKey
