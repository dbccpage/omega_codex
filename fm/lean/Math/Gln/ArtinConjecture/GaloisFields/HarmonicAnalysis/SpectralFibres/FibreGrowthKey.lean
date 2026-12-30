import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.FibreFamilyKey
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

theorem fib_l1 [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ))
    (ν : Measure (Dat k × ℂ)) [IsFiniteMeasure ν] (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z) (E : Dat k × ℂ → RamanujanSelberg.G k r → ℂ)
    (hF : IsFibreFamily₂ Z Sg ev ν U E) : ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∀ᵐ x ∂Z.μ, ∫⁻ p, ‖E p x‖ₑ ∂ν ≤ ENNReal.ofReal (‖ev x‖ * ‖U‖ * M₀) := by
  refine ⟨(measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * 1, by positivity, ?_⟩
  filter_upwards [hF.2.1, hF.2.2.1] with x hm hrep
  have hEx : Measurable fun p => E p x := hF.1.comp (measurable_id.prodMk measurable_const)
  set s : Dat k × ℂ → ℂ := fun p => if E p x = 0 then 0 else star (E p x) / (‖E p x‖ : ℂ) with hs
  have hsm : Measurable s := by
    refine Measurable.ite (hEx (measurableSet_singleton 0)) measurable_const ?_
    exact (continuous_star.measurable.comp hEx).div (Complex.measurable_ofReal.comp hEx.norm)
  have hsb : ∀ p, ‖s p‖ ≤ 1 := by
    intro p; simp only [hs]; split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h)]
  have hsL : MemLp s 2 ν := MemLp.of_bound hsm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hsb)
  have h1 := hrep (hsL.toLp s)
  have h2 : ∫ p, E p x * (hsL.toLp s) p ∂ν = ((∫ p, ‖E p x‖ ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hsL.coeFn_toLp] with p hp
    rw [hp]; simp only [hs]; split_ifs with h
    · simp [h]
    · have hn : ((‖E p x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      rw [mul_div_assoc', div_eq_iff hn]
      have := Complex.mul_conj' (E p x)
      rw [show star (E p x) = (starRingEnd ℂ) (E p x) from rfl, this]
      push_cast; ring
  have hnorm : ‖hsL.toLp s‖ ≤ (measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * 1 :=
    Lp.norm_le_of_ae_bound zero_le_one (by filter_upwards [hsL.coeFn_toLp] with p hp; rw [hp]; exact hsb p)
  have hint : Integrable (fun p => E p x) ν := hm.integrable (by norm_num)
  rw [← ofReal_integral_norm_eq_lintegral_enorm hint]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ‖((∫ p, ‖E p x‖ ∂ν : ℝ) : ℂ)‖ ≤ ‖ev x‖ * ‖U‖ * ((measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * 1) := by
    rw [← h2, h1]
    calc ‖ev x (U (hsL.toLp s))‖ ≤ ‖ev x‖ * ‖U (hsL.toLp s)‖ := (ev x).le_opNorm _
      _ ≤ ‖ev x‖ * (‖U‖ * ‖hsL.toLp s‖) := by gcongr; exact U.le_opNorm _
      _ ≤ ‖ev x‖ * (‖U‖ * ((measureUnivNNReal ν : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹) * 1)) := by gcongr
      _ = _ := by ring
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  exact (le_abs_self _).trans h3

theorem lint_left_le (Z : Fix k r) (f : RamanujanSelberg.G k r → ℝ≥0∞) (c : RamanujanSelberg.G k r) (Ω S : Set (RamanujanSelberg.G k r))
    (hS : ∀ h ∈ Ω, c * h ∈ S) : ∫⁻ h in Ω, f (c * h) ∂Z.μ ≤ ∫⁻ x in S, f x ∂Z.μ := by
  haveI := Z.h
  have e := (measurePreserving_mul_left Z.μ c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.mulLeft c).measurableEmbedding f ((fun x => c⁻¹ * x) ⁻¹' Ω)
  have hpre : (fun x => c * x) ⁻¹' ((fun x => c⁻¹ * x) ⁻¹' Ω) = Ω := by
    ext h; simp
  rw [hpre] at e
  rw [e]
  refine lintegral_mono_set fun x hx => ?_
  have : c * (c⁻¹ * x) ∈ S := hS _ hx
  rwa [mul_inv_cancel_left] at this

theorem grow_one [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (T0 : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ)) (hev : IsEvaluationFamily Z Sg T0 ev) (ν : Measure (Dat k × ℂ)) [IsFiniteMeasure ν]
    (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z) (E : Dat k × ℂ → RamanujanSelberg.G k r → ℂ) (hF : IsFibreFamily₂ Z Sg ev ν U E)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hL1 : ∀ᵐ x ∂Z.μ, ∫⁻ p, ‖E p x‖ₑ ∂ν ≤ ENNReal.ofReal (‖ev x‖ * ‖U‖ * M₀))
    (Ω : Set (RamanujanSelberg.G k r)) (hΩ : IsCompact Ω) (hvol : ∃ B C : ℝ, ∀ T : ℝ, 1 ≤ T →
      Z.μ (Ω * {g | IsArchimedeanElement g ∧ htI g ≤ T} * Ω) ≤ ENNReal.ofReal (C * T ^ B)) :
    ∀ᵐ p ∂ν, ∃ A C : ℝ, ∀ a ∈ Ω, ∀ g, IsArchimedeanElement g →
      IntegrableOn (fun h => E p (a * g * h)) Ω Z.μ ∧ ∫ h in Ω, ‖E p (a * g * h)‖ ∂Z.μ ≤ C * htI g ^ A := by
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI : SigmaFinite Z.μ := inferInstance
  obtain ⟨B, Cv, hV⟩ := hvol
  obtain ⟨A', C', hE'⟩ := hev.2.1 Ω hΩ
  set A₁ := max A' 0 with hA₁
  set Cm := max C' 0 with hCm
  set Bp := max B 0 with hBp
  set Cp := max Cv 0 with hCp
  have hA₁0 : 0 ≤ A₁ := le_max_right _ _
  have hCm0 : 0 ≤ Cm := le_max_right _ _
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set S : ℕ → Set (RamanujanSelberg.G k r) := fun j => Ω * {g | IsArchimedeanElement g ∧ htI g ≤ (2 : ℝ) ^ j} * Ω with hS
  set K0 : ℝ := Cm * ‖U‖ * M₀ * Cp with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set W : ℕ → ℝ := fun j => K0 * ((2 : ℝ) ^ j) ^ (A₁ + Bp) with hW
  have hW0 : ∀ j, 0 ≤ W j := fun j => by positivity
  set I : ℕ → (Dat k × ℂ) → ℝ≥0∞ := fun j p => ∫⁻ x in S j, ‖E p x‖ₑ ∂Z.μ with hI
  have hEm : Measurable fun q : (Dat k × ℂ) × RamanujanSelberg.G k r => ‖E q.1 q.2‖ₑ := hF.1.enorm
  have hIm : ∀ j, Measurable (I j) := fun j => hEm.lintegral_prod_right'
  have h2j : ∀ j : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ j := fun j => one_le_pow₀ one_le_two
  have hIb : ∀ j, ∫⁻ p, I j p ∂ν ≤ ENNReal.ofReal (W j) := by
    intro j
    have hsw : ∫⁻ p, I j p ∂ν = ∫⁻ x in S j, ∫⁻ p, ‖E p x‖ₑ ∂ν ∂Z.μ :=
      lintegral_lintegral_swap hEm.aemeasurable
    set c₁ : ℝ := Cm * ((2 : ℝ) ^ j) ^ A₁ with hc₁
    have hb : ∀ x ∈ S j, ‖ev x‖ ≤ c₁ := by
      rintro x ⟨y, ⟨a, ha, g, ⟨hg1, hg2⟩, rfl⟩, b, hb, rfl⟩
      have h0 := hE' a ha b hb g hg1
      have ht1 : 1 ≤ htI g := ArtinGaloisProofs.AutomorphicKernelBound.one_le_ht g
      have e1 : htI g ^ A' ≤ htI g ^ A₁ := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)
      have e2 : htI g ^ A₁ ≤ ((2 : ℝ) ^ j) ^ A₁ := Real.rpow_le_rpow (by linarith) hg2 hA₁0
      have e3 : 0 ≤ htI g ^ A' := Real.rpow_nonneg (by linarith) _
      calc ‖ev (a * g * b)‖ ≤ C' * htI g ^ A' := h0
        _ ≤ Cm * htI g ^ A' := mul_le_mul_of_nonneg_right (le_max_left _ _) e3
        _ ≤ Cm * ((2 : ℝ) ^ j) ^ A₁ := mul_le_mul_of_nonneg_left (e1.trans e2) hCm0
    have hm : MeasurableSet {x | ‖ev x‖ ≤ c₁} := measurableSet_le hev.1.norm.measurable measurable_const
    have hin : ∀ᵐ x ∂(Z.μ.restrict (S j)), ‖ev x‖ ≤ c₁ := by
      rw [ae_iff, show {a | ¬‖ev a‖ ≤ c₁} = {x | ‖ev x‖ ≤ c₁}ᶜ from rfl, Measure.restrict_apply hm.compl]
      convert measure_empty (μ := Z.μ)
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro h1 h2
      exact h1 (hb x h2)
    have hae : ∀ᵐ x ∂(Z.μ.restrict (S j)), ∫⁻ p, ‖E p x‖ₑ ∂ν ≤ ENNReal.ofReal (c₁ * ‖U‖ * M₀) := by
      filter_upwards [ae_restrict_of_ae hL1, hin] with x h1 h2
      exact h1.trans (ENNReal.ofReal_le_ofReal (by gcongr))
    have hvj : Z.μ (S j) ≤ ENNReal.ofReal (Cp * ((2 : ℝ) ^ j) ^ Bp) := by
      refine (hV _ (h2j j)).trans (ENNReal.ofReal_le_ofReal ?_)
      have e3 : 0 ≤ ((2 : ℝ) ^ j) ^ B := Real.rpow_nonneg (by linarith [h2j j]) _
      calc Cv * ((2 : ℝ) ^ j) ^ B ≤ Cp * ((2 : ℝ) ^ j) ^ B := mul_le_mul_of_nonneg_right (le_max_left _ _) e3
        _ ≤ Cp * ((2 : ℝ) ^ j) ^ Bp :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (h2j j) (le_max_left _ _)) hCp0
    have hc10 : 0 ≤ c₁ * ‖U‖ * M₀ := by positivity
    rw [hsw]
    calc ∫⁻ x in S j, ∫⁻ p, ‖E p x‖ₑ ∂ν ∂Z.μ ≤ ∫⁻ x in S j, ENNReal.ofReal (c₁ * ‖U‖ * M₀) ∂Z.μ :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (c₁ * ‖U‖ * M₀) * Z.μ (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (c₁ * ‖U‖ * M₀) * ENNReal.ofReal (Cp * ((2 : ℝ) ^ j) ^ Bp) := by gcongr
      _ = ENNReal.ofReal (W j) := by
        rw [← ENNReal.ofReal_mul hc10]
        congr 1
        simp only [hW, hc₁, hK0]
        rw [Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
        ring
  set w : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((1 / 2 : ℝ) ^ j / (1 + W j)) with hw
  set Fp : (Dat k × ℂ) → ℝ≥0∞ := fun p => ∑' j, I j p * w j with hFp
  have hFm : Measurable Fp := Measurable.ennreal_tsum fun j => (hIm j).mul_const _
  have hFint : ∫⁻ p, Fp p ∂ν ≠ ∞ := by
    rw [hFp, lintegral_tsum fun j => ((hIm j).mul_const _).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) ?_ (ENNReal.tsum_le_tsum fun j => ?_)
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (by simp)
    · rw [lintegral_mul_const _ (hIm j)]
      calc (∫⁻ p, I j p ∂ν) * w j ≤ ENNReal.ofReal (W j) * w j := by gcongr; exact hIb j
        _ = ENNReal.ofReal (W j * ((1 / 2 : ℝ) ^ j / (1 + W j))) := (ENNReal.ofReal_mul (hW0 j)).symm
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_div_assoc', div_le_iff₀ (by linarith [hW0 j])]
            have : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
            nlinarith
        _ = (2⁻¹ : ℝ≥0∞) ^ j := by
            rw [ENNReal.ofReal_pow (by norm_num)]
            congr 1
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp
  filter_upwards [ae_lt_top hFm hFint] with p hp
  set Cf := (Fp p).toReal with hCf
  have hCf0 : 0 ≤ Cf := ENNReal.toReal_nonneg
  have hwpos : ∀ j, 0 < (1 / 2 : ℝ) ^ j / (1 + W j) := fun j => by
    have := hW0 j; positivity
  have hIj : ∀ j, I j p ≠ ∞ ∧ (I j p).toReal ≤ Cf * ((1 + W j) * 2 ^ j) := by
    intro j
    have hle : I j p * w j ≤ Fp p := ENNReal.le_tsum (f := fun j => I j p * w j) j
    have hw0 : w j ≠ 0 := by simp only [hw]; exact (ENNReal.ofReal_pos.2 (hwpos j)).ne'
    have hne : I j p ≠ ∞ := by
      intro h; rw [h, ENNReal.top_mul hw0] at hle; exact (lt_of_le_of_lt hle hp).ne rfl
    refine ⟨hne, ?_⟩
    have h1 : (I j p).toReal * ((1 / 2 : ℝ) ^ j / (1 + W j)) ≤ Cf := by
      have := ENNReal.toReal_mono hp.ne hle
      rwa [ENNReal.toReal_mul, hw, ENNReal.toReal_ofReal (hwpos j).le] at this
    have h2 : (1 / 2 : ℝ) ^ j / (1 + W j) * ((1 + W j) * 2 ^ j) = 1 := by
      have : (1 + W j) ≠ 0 := by linarith [hW0 j]
      field_simp
      rw [← mul_pow]; norm_num
    calc (I j p).toReal = (I j p).toReal * ((1 / 2 : ℝ) ^ j / (1 + W j)) * ((1 + W j) * 2 ^ j) := by
          rw [mul_assoc, h2, mul_one]
      _ ≤ Cf * ((1 + W j) * 2 ^ j) := mul_le_mul_of_nonneg_right h1 (by have := hW0 j; positivity)
  refine ⟨A₁ + Bp + 1, Cf * (1 + K0) * (2 : ℝ) ^ (A₁ + Bp + 1), fun a ha g hg => ?_⟩
  have ht1 : 1 ≤ htI g := ArtinGaloisProofs.AutomorphicKernelBound.one_le_ht g
  obtain ⟨nn, hn1, hn2⟩ := exists_nat_pow_near ht1 one_lt_two
  set j := nn + 1 with hj
  have hle : ∫⁻ h in Ω, ‖E p (a * g * h)‖ₑ ∂Z.μ ≤ I j p := by
    refine lint_left_le Z (fun x => ‖E p x‖ₑ) (a * g) Ω (S j) fun h hh => ?_
    exact Set.mul_mem_mul (Set.mul_mem_mul ha ⟨hg, hn2.le⟩) hh
  have hAE : AEStronglyMeasurable (fun h => E p (a * g * h)) (Z.μ.restrict Ω) :=
    (hF.1.comp (measurable_const.prodMk (measurable_const_mul (a * g)))).aestronglyMeasurable
  refine ⟨⟨hAE, lt_of_le_of_lt hle (hIj j).1.lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hAE]
  have hX : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ (A₁ + Bp) := Real.one_le_rpow (h2j j) (by positivity)
  have h2t : (2 : ℝ) ^ j ≤ 2 * htI g := by rw [hj, pow_succ]; linarith
  calc (∫⁻ h in Ω, ‖E p (a * g * h)‖ₑ ∂Z.μ).toReal ≤ (I j p).toReal := ENNReal.toReal_mono (hIj j).1 hle
    _ ≤ Cf * ((1 + W j) * 2 ^ j) := (hIj j).2
    _ ≤ Cf * ((1 + K0) * ((2 : ℝ) ^ j) ^ (A₁ + Bp + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCf0
        rw [Real.rpow_add_one (by positivity)]
        simp only [hW]
        nlinarith [mul_le_mul_of_nonneg_left hX hK00]
    _ ≤ Cf * ((1 + K0) * (2 * htI g) ^ (A₁ + Bp + 1)) := by
        gcongr
    _ = Cf * (1 + K0) * (2 : ℝ) ^ (A₁ + Bp + 1) * htI g ^ (A₁ + Bp + 1) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]; ring

theorem kfGr : KfGr := by
  unfold KfGr
  intro hKer hAp hUn hVol k _ _ _ r Z hr Sg T0 ev hev ν U hν E hF
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  obtain ⟨M₀, hM₀, hL1⟩ := fib_l1 Z Sg ev ν U E hF
  set K := CompactExhaustion.choice (RamanujanSelberg.G k r)
  have key : ∀ n, ∀ᵐ p ∂ν, ∃ A C : ℝ, ∀ a ∈ K n, ∀ g, IsArchimedeanElement g →
      IntegrableOn (fun h => E p (a * g * h)) (K n) Z.μ ∧ ∫ h in K n, ‖E p (a * g * h)‖ ∂Z.μ ≤ C * htI g ^ A :=
    fun n => grow_one Z Sg T0 ev hev ν U E hF M₀ hM₀ hL1 (K n) (K.isCompact n)
      (hVol k r Z hr (K n) (K.isCompact n))
  filter_upwards [ae_all_iff.2 key] with p hp Ω hΩ
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hΩ
  obtain ⟨A, C, hAC⟩ := hp n
  refine ⟨A, C, fun a ha g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hAC a (hn ha) g hg
  exact ⟨h1.mono_set hn, (setIntegral_mono_set h1.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun x hx => hn hx)).trans h2⟩

end ArtinGaloisProofs.SmoothingAdjointKey
