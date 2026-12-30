import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.DeterminingFamilyKey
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

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem R_congr_ae (Z : Fix k r) {F F' : RamanujanSelberg.G k r → ℂ} (h : F =ᵐ[Z.μ] F') (β : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    Z.R β F g = Z.R β F' g := by
  haveI := Z.h
  unfold Fix.R
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_mul_left Z.μ g).quasiMeasurePreserving.ae h] with h' hh
  rw [hh]

theorem lint_right_le (Z : Fix k r) (f : RamanujanSelberg.G k r → ℝ≥0∞) (c : RamanujanSelberg.G k r) (Ω S : Set (RamanujanSelberg.G k r))
    (hS : ∀ h ∈ Ω, h * c ∈ S) : ∫⁻ h in Ω, f (h * c) ∂Z.μ ≤ ∫⁻ x in S, f x ∂Z.μ := by
  haveI := Z.h
  haveI : Z.μ.IsMulRightInvariant := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have e := (measurePreserving_mul_right Z.μ c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.mulRight c).measurableEmbedding f ((fun x => x * c⁻¹) ⁻¹' Ω)
  have hpre : (fun x => x * c) ⁻¹' ((fun x => x * c⁻¹) ⁻¹' Ω) = Ω := by
    ext h; simp
  rw [hpre] at e
  rw [e]
  refine lintegral_mono_set fun x hx => ?_
  have : x * c⁻¹ * c ∈ S := hS _ hx
  rwa [inv_mul_cancel_right] at this

theorem loc_E [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (T0 : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ)) (hev : IsEvaluationFamily Z Sg T0 ev) (ν : Measure (Dat k × ℂ)) [IsFiniteMeasure ν]
    (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z) (E : Dat k × ℂ → RamanujanSelberg.G k r → ℂ) (hF : IsFibreFamily₂ Z Sg ev ν U E)
    (K : Set (RamanujanSelberg.G k r)) (hK : IsCompact K) : ∫⁻ x in K, ∫⁻ p, ‖E p x‖ₑ ∂ν ∂Z.μ < ∞ := by
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  obtain ⟨M₀, hM₀, hL1⟩ := fib_l1 Z Sg ev ν U E hF
  obtain ⟨Bk, hBk⟩ := hK.exists_bound_of_continuousOn hev.1.norm.continuousOn
  have hb : ∀ᵐ x ∂(Z.μ.restrict K), ∫⁻ p, ‖E p x‖ₑ ∂ν ≤ ENNReal.ofReal (Bk * ‖U‖ * M₀) := by
    filter_upwards [ae_restrict_of_ae hL1, ae_restrict_mem hK.measurableSet] with x h1 h2
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have := hBk x h2
    rw [Real.norm_eq_abs, abs_norm] at this
    gcongr
  calc ∫⁻ x in K, ∫⁻ p, ‖E p x‖ₑ ∂ν ∂Z.μ ≤ ∫⁻ x in K, ENNReal.ofReal (Bk * ‖U‖ * M₀) ∂Z.μ := lintegral_mono_ae hb
    _ = ENNReal.ofReal (Bk * ‖U‖ * M₀) * Z.μ K := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem loc_R [IsTotallyComplex k] {X : Type} [MeasurableSpace X] (Z : Fix k r) (ν : Measure X) [IsFiniteMeasure ν]
    (f : X → RamanujanSelberg.G k r → ℂ) (hf : Measurable (Function.uncurry f))
    (hloc : ∀ K : Set (RamanujanSelberg.G k r), IsCompact K → ∫⁻ x in K, ∫⁻ p, ‖f p x‖ₑ ∂ν ∂Z.μ < ∞)
    (β : RamanujanSelberg.G k r → ℂ) (hβ : Continuous β) (hβs : HasCompactSupport β) :
    Measurable (Function.uncurry fun p x => Z.R β (f p) x) ∧
    ∀ K : Set (RamanujanSelberg.G k r), IsCompact K → ∫⁻ x in K, ∫⁻ p, ‖Z.R β (f p) x‖ₑ ∂ν ∂Z.μ < ∞ := by
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI : SigmaFinite Z.μ := inferInstance
  have hFm : Measurable fun q : (X × RamanujanSelberg.G k r) × RamanujanSelberg.G k r => β q.2 * f q.1.1 (q.1.2 * q.2) :=
    (hβ.measurable.comp measurable_snd).mul (hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).mul measurable_snd)))
  refine ⟨hFm.stronglyMeasurable.integral_prod_right.measurable, fun K hK => ?_⟩
  obtain ⟨Bβ, hBβ⟩ := hβ.bounded_above_of_compact_support hβs
  have hS : IsCompact (K * tsupport β) := hK.mul hβs
  set ind : RamanujanSelberg.G k r → ℝ≥0∞ := (tsupport β).indicator (fun _ => ENNReal.ofReal Bβ) with hind
  have hindm : Measurable ind := measurable_const.indicator (isClosed_tsupport β).measurableSet
  have hind_lt : ∀ h, ind h ≠ ∞ := fun h => by
    simp only [hind]; by_cases hh : h ∈ tsupport β
    · rw [Set.indicator_of_mem hh]; exact ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem hh]; exact ENNReal.zero_ne_top
  have h1 : ∀ x p, ‖Z.R β (f p) x‖ₑ ≤ ∫⁻ h, ind h * ‖f p (x * h)‖ₑ ∂Z.μ := by
    intro x p
    unfold Fix.R
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun h => ?_)
    by_cases hh : h ∈ tsupport β
    · rw [hind, Set.indicator_of_mem hh, enorm_mul, ← ofReal_norm_eq_enorm (β h)]
      gcongr; exact hBβ h
    · simp [image_eq_zero_of_notMem_tsupport hh]
  have hfxh : Measurable fun q : (RamanujanSelberg.G k r × X) × RamanujanSelberg.G k r => ind q.2 * ‖f q.1.2 (q.1.1 * q.2)‖ₑ :=
    (hindm.comp measurable_snd).mul (hf.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).mul measurable_snd))).enorm
  have hxhp : Measurable fun q : (RamanujanSelberg.G k r × RamanujanSelberg.G k r) × X => ind q.1.2 * ‖f q.2 (q.1.1 * q.1.2)‖ₑ :=
    (hindm.comp (measurable_snd.comp measurable_fst)).mul (hf.comp (measurable_snd.prodMk
      ((measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst)))).enorm
  have hIS := hloc _ hS
  calc ∫⁻ x in K, ∫⁻ p, ‖Z.R β (f p) x‖ₑ ∂ν ∂Z.μ
      ≤ ∫⁻ x in K, ∫⁻ p, ∫⁻ h, ind h * ‖f p (x * h)‖ₑ ∂Z.μ ∂ν ∂Z.μ :=
        lintegral_mono fun x => lintegral_mono fun p => h1 x p
    _ = ∫⁻ x in K, ∫⁻ h, ∫⁻ p, ind h * ‖f p (x * h)‖ₑ ∂ν ∂Z.μ ∂Z.μ := by
        refine lintegral_congr fun x => ?_
        exact lintegral_lintegral_swap (((hindm.comp measurable_snd).mul (hf.comp (measurable_fst.prodMk
          ((measurable_const_mul x).comp measurable_snd))).enorm).aemeasurable)
    _ = ∫⁻ h, ∫⁻ x in K, ∫⁻ p, ind h * ‖f p (x * h)‖ₑ ∂ν ∂Z.μ ∂Z.μ :=
        lintegral_lintegral_swap (hxhp.lintegral_prod_right').aemeasurable
    _ = ∫⁻ h, ind h * ∫⁻ x in K, ∫⁻ p, ‖f p (x * h)‖ₑ ∂ν ∂Z.μ ∂Z.μ := by
        refine lintegral_congr fun h => ?_
        rw [← lintegral_const_mul' _ _ (hind_lt h)]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ (hind_lt h)]
    _ ≤ ∫⁻ h, ind h * ∫⁻ y in K * tsupport β, ∫⁻ p, ‖f p y‖ₑ ∂ν ∂Z.μ ∂Z.μ := by
        refine lintegral_mono fun h => ?_
        by_cases hh : h ∈ tsupport β
        · exact mul_le_mul' le_rfl (lint_right_le Z (fun y => ∫⁻ p, ‖f p y‖ₑ ∂ν) h K _
            fun x hx => Set.mul_mem_mul hx hh)
        · simp [hind, Set.indicator_of_notMem hh]
    _ = (∫⁻ h, ind h ∂Z.μ) * ∫⁻ y in K * tsupport β, ∫⁻ p, ‖f p y‖ₑ ∂ν ∂Z.μ := lintegral_mul_const _ hindm
    _ < ∞ := by
        refine ENNReal.mul_lt_top ?_ hIS
        rw [hind, lintegral_indicator_const (isClosed_tsupport β).measurableSet]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hβs.measure_lt_top

theorem BM_mul_of_BM {X : Type} [MeasurableSpace X] {f g : X → ℂ} (hf : IsBoundedMeasurable₃ f) (hg : IsBoundedMeasurable₃ g) : IsBoundedMeasurable₃ (fun x => f x * g x) := by
  obtain ⟨hfm, Bf, hBf⟩ := hf
  obtain ⟨hgm, Bg, hBg⟩ := hg
  refine ⟨hfm.mul hgm, Bf * Bg, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hBf x) (hBg x) (norm_nonneg _) ((norm_nonneg _).trans (hBf x))

theorem L2_sum [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {n : ℕ} (F : Fin n → RamanujanSelberg.G k r → ℂ)
    (hF : ∀ i, Z.L2 Sg (F i)) :
    ∃ h : Z.L2 Sg (fun g => ∑ i, F i g), h.2.2.2.toLp (fun g => ∑ i, F i g) = ∑ i, (hF i).2.2.2.toLp (F i) := by
  have hs : ∀ s : Finset (Fin n), (fun g => ∑ i ∈ s, F i g) =ᵐ[Z.μ.restrict Z.D] ⇑(∑ i ∈ s, (hF i).2.2.2.toLp (F i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (Z.μ.restrict Z.D)] with g hg
      simp only [Finset.sum_empty]; rw [hg]; rfl
    | insert a s ha ih =>
      filter_upwards [ih, (hF a).2.2.2.coeFn_toLp, Lp.coeFn_add ((hF a).2.2.2.toLp (F a))
        (∑ i ∈ s, (hF i).2.2.2.toLp (F i))] with g h1 h2 h3
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h3, Pi.add_apply, h1, h2]
  have hL : Z.L2 Sg (fun g => ∑ i, F i g) :=
    ⟨continuous_finset_sum _ fun i _ => (hF i).1, fun a g => Finset.sum_congr rfl fun i _ => (hF i).2.1 a g,
      fun v hv x hx g => Finset.sum_congr rfl fun i _ => (hF i).2.2.1 v hv x hx g,
      memLp_finsetSum _ fun i _ => (hF i).2.2.2⟩
  refine ⟨hL, ?_⟩
  rw [← Lp.toLp_coeFn (∑ i, (hF i).2.2.2.toLp (F i)) (Lp.memLp _)]
  exact (MemLp.toLp_eq_toLp_iff _ _).2 (hs Finset.univ)

end ArtinGaloisProofs.SmoothingAdjointKey
