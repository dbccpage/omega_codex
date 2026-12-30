import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal Classical Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicUnfolding

theorem polish (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space G] : PolishSpace G := by
  letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  haveI : IsRightUniformGroup G := ⟨rfl⟩
  haveI : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  haveI : (uniformity G).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace G := TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  infer_instance

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem range_meas (π : G → X) (hπ : Continuous π) : MeasurableSet (range π) := by
  have : range π = ⋃ n, π '' compactCovering G n := by
    rw [← image_iUnion, iUnion_compactCovering, image_univ]
  rw [this]
  exact MeasurableSet.iUnion fun n => ((isCompact_compactCovering G n).image hπ).isClosed.measurableSet

theorem kernel (π : G → X) (hπ : Continuous π) (ρ : Measure G) [SFinite ρ]
    (hρ : ∀ g g', π g = π g' → ρ.map (· * g) = ρ.map (· * g')) :
    ∃ κ : Kernel X G, ∀ g, κ (π g) = ρ.map (· * g) := by
  haveI := polish G
  let κ : X → Measure G := fun x => if h : ∃ g, π g = x then ρ.map (· * h.choose) else 0
  have hκ : ∀ g, κ (π g) = ρ.map (· * g) := fun g => by
    have h : ∃ g', π g' = π g := ⟨g, rfl⟩
    simp only [κ, dif_pos h]
    exact hρ _ _ h.choose_spec
  refine ⟨⟨κ, Measure.measurable_of_measurable_coe _ fun s hs => ?_⟩, hκ⟩
  refine measurable_of_restrict_of_restrict_compl (range_meas π hπ) ?_ ?_
  · rw [← hπ.measurable.measurable_comp_iff_restrict]
    have e : ((fun x => κ x s) ∘ π) = fun g => ρ ((fun p => (p, g)) ⁻¹' {z : G × G | z.1 * z.2 ∈ s}) := by
      funext g
      simp only [Function.comp, hκ]
      rw [Measure.map_apply (measurable_mul_const g) hs]; rfl
    rw [e]
    exact measurable_measure_prodMk_right ((measurable_fst.mul measurable_snd) hs)
  · have e : (range π)ᶜ.domRestrict (fun x => κ x s) = fun _ => 0 := by
      funext x
      have : ¬ ∃ g, π g = x.1 := x.2
      show κ x.1 s = 0
      simp only [κ, dif_neg this]; rfl
    rw [e]; exact measurable_const

theorem haar_eq (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : G → X) (hπ : Continuous π) (ρ : Measure G)
    [IsFiniteMeasureOnCompacts ρ] (h0 : ρ ≠ 0) (exists_place_above₆ : ∀ g, ∀ᵐ p ∂ρ, π (p * g) = π g) (κ : Kernel X G) (hκ : ∀ g, κ (π g) = ρ.map (· * g))
    (a : G → X → X) (ha : ∀ k, Measurable (a k)) (hπa : ∀ g k, π (g * k) = a k (π g))
    (l : G → ℝ) (hl : Continuous l) (hlm : ∀ g k, l (g * k) = l g + l k)
    (lam : Measure X) [IsFiniteMeasureOnCompacts lam] (hl0 : lam ≠ 0)
    (hlam : ∀ k, lam.map (a k) = ENNReal.ofReal (Real.exp (-l k)) • lam) (hae : ∀ᵐ x ∂lam, ∃ g, π g = x) :
    ∃ c > (0 : ℝ), μ.withDensity (fun g => ENNReal.ofReal (Real.exp (l g))) = ENNReal.ofReal c • lam.bind κ := by
  set ν := lam.bind κ with hν
  have L : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂ν = ∫⁻ x, ∫⁻ g, f g ∂κ x ∂lam := fun f hf =>
    Measure.lintegral_bind κ.measurable.aemeasurable hf.aemeasurable
  have R : ∀ (f : G → ℝ≥0∞) k, Measurable f → ∫⁻ g, f (g * k) ∂ν = ENNReal.ofReal (Real.exp (-l k)) * ∫⁻ g, f g ∂ν := by
    intro f k hf
    have hfk : Measurable fun g => f (g * k) := hf.comp (measurable_mul_const k)
    rw [L _ hfk, L _ hf, ← smul_eq_mul, ← lintegral_smul_measure, ← hlam, lintegral_map hf.lintegral_kernel (ha k)]
    refine lintegral_congr_ae (hae.mono ?_)
    rintro x ⟨g, rfl⟩
    simp only
    rw [← hπa, hκ, hκ, lintegral_map hfk (measurable_mul_const g), lintegral_map hf (measurable_mul_const _)]
    simp only [mul_assoc]
  have fin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    have hm := hK.isClosed.measurableSet
    have hm' := (hK.image hπ).isClosed.measurableSet
    rw [hν, Measure.bind_apply hm κ.measurable.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := (π '' K).indicator fun _ => ρ (K * K⁻¹)) (hae.mono ?_)) ?_
    · rintro x ⟨g, rfl⟩
      by_cases h : π g ∈ π '' K
      · rw [indicator_of_mem h]
        obtain ⟨g', hg', e⟩ := h
        rw [← e, hκ, Measure.map_apply (measurable_mul_const _) hm]
        exact measure_mono fun p hp => ⟨p * g', hp, g'⁻¹, by simpa using hg', by simp⟩
      · rw [indicator_of_notMem h, hκ, Measure.map_apply (measurable_mul_const _) hm]
        refine le_of_eq (measure_mono_null ?_ (ae_iff.1 (exists_place_above₆ g)))
        intro p hp e
        exact h ⟨p * g, hp, e⟩
    · rw [lintegral_indicator_const hm']
      exact ENNReal.mul_lt_top (hK.mul hK.inv).measure_lt_top (hK.image hπ).measure_lt_top⟩
  have ne : ν ≠ 0 := by
    intro h
    have h1 := L (fun _ => 1) measurable_const
    rw [h, lintegral_zero_measure, lintegral_congr_ae (g := fun _ => ρ univ) (hae.mono ?_), lintegral_const] at h1
    · rcases mul_eq_zero.1 h1.symm with h2 | h2
      · exact h0 (Measure.measure_univ_eq_zero.1 h2)
      · exact hl0 (Measure.measure_univ_eq_zero.1 h2)
    · rintro x ⟨g, rfl⟩
      simp only
      rw [hκ, lintegral_map measurable_const (measurable_mul_const g)]; simp
  have m1 : Measurable fun g => ENNReal.ofReal (Real.exp (-l g)) := (Real.measurable_exp.comp hl.measurable.neg).ennreal_ofReal
  have m2 : Measurable fun g => ENNReal.ofReal (Real.exp (l g)) := (Real.measurable_exp.comp hl.measurable).ennreal_ofReal
  have one : ∀ t : ℝ, ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (Real.exp t) = 1 := fun t => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  set ν' := ν.withDensity fun g => ENNReal.ofReal (Real.exp (-l g)) with hν'
  haveI : IsLocallyFiniteMeasure ν' := IsLocallyFiniteMeasure.withDensity_ofReal (Real.continuous_exp.comp hl.neg)
  haveI : ν'.IsMulRightInvariant := ⟨fun k => by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hfk : Measurable fun g => f (g * k) := hf.comp (measurable_mul_const k)
    rw [lintegral_map hf (measurable_mul_const k), hν', lintegral_withDensity_eq_lintegral_mul _ m1 hfk,
      lintegral_withDensity_eq_lintegral_mul _ m1 hf]
    have h1 := R (fun g => ENNReal.ofReal (Real.exp (-l g)) * f g) k (m1.mul hf)
    have h2 : ∀ g, ENNReal.ofReal (Real.exp (-l g)) * f (g * k) =
        ENNReal.ofReal (Real.exp (l k)) * (ENNReal.ofReal (Real.exp (-l (g * k))) * f (g * k)) := fun g => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hlm]
      congr 3; ring
    simp only [Pi.mul_apply, h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (l k))), one, one_mul]⟩
  haveI : μ.inv.IsHaarMeasure := {}
  obtain ⟨c, hc⟩ : ∃ c : NNReal, ν'.inv = c • μ.inv := ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  have e1 : ν' = c • μ := by
    ext s hs
    have := congrArg (fun m : Measure G => m s⁻¹) hc
    simpa only [Measure.inv_apply, Measure.smul_apply, inv_inv] using this
  have e2 : ν = (c : ℝ≥0∞) • μ.withDensity fun g => ENNReal.ofReal (Real.exp (l g)) := by
    rw [← withDensity_smul_measure, ← ENNReal.smul_def, ← e1, hν', ← withDensity_mul _ m1 m2]
    have : ((fun g => ENNReal.ofReal (Real.exp (-l g))) * fun g => ENNReal.ofReal (Real.exp (l g))) = 1 := funext fun g => one _
    rw [this, withDensity_one]
  have c0 : c ≠ 0 := by
    rintro rfl
    exact ne (by rw [e2]; simp)
  have c1 : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 c0)
  refine ⟨(c : ℝ)⁻¹, inv_pos.2 c1, ?_⟩
  rw [e2, smul_smul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_pos.2 c1).le, inv_mul_cancel₀ c1.ne']; simp

theorem integral_eq (μ : Measure G) (π : G → X) (hπ : Continuous π) (ρ : Measure G)
    (exists_place_above₆ : ∀ g, ∀ᵐ p ∂ρ, π (p * g) = π g) (κ : Kernel X G) (hκ : ∀ g, κ (π g) = ρ.map (· * g))
    (l : G → ℝ) (hl : Continuous l) (lam : Measure X) (hae : ∀ᵐ x ∂lam, ∃ g, π g = x) (c : ℝ) (hc : 0 < c)
    (e : μ.withDensity (fun g => ENNReal.ofReal (Real.exp (l g))) = ENNReal.ofReal c • lam.bind κ)
    (w : G → ℂ) (hw : Measurable w) (Ψ : X → ℝ) (hΨ : Measurable Ψ) (iΨ : Integrable Ψ lam) (M : ℝ≥0∞) (hM : M < ⊤)
    (hb : ∀ g, ∫⁻ p, ‖w (p * g)‖ₑ ∂ρ ≤ M) :
    Integrable (fun g => w g * (Real.exp (l g) * Ψ (π g) : ℝ)) μ ∧
      ∫ g, w g * (Real.exp (l g) * Ψ (π g) : ℝ) ∂μ = c * ∫ x, Ψ x * ∫ g, w g ∂κ x ∂lam := by
  have m2 : Measurable fun g => ENNReal.ofReal (Real.exp (l g)) := (Real.measurable_exp.comp hl.measurable).ennreal_ofReal
  have mu : Measurable fun g => (Ψ (π g) : ℂ) * w g := (Complex.measurable_ofReal.comp (hΨ.comp hπ.measurable)).mul hw
  have i1 : Integrable (fun g => (Ψ (π g) : ℂ) * w g) (lam.bind κ) := by
    refine ⟨mu.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
    rw [Measure.lintegral_bind κ.measurable.aemeasurable mu.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun x => ‖Ψ x‖ₑ * M) (hae.mono ?_)) ?_
    · rintro x ⟨g, rfl⟩
      rw [hκ, lintegral_map mu.enorm (measurable_mul_const g),
        lintegral_congr_ae (g := fun p => ‖Ψ (π g)‖ₑ * ‖w (p * g)‖ₑ) ((exists_place_above₆ g).mono fun p hp => ?_),
        lintegral_const_mul' _ _ enorm_ne_top]
      · exact mul_le_mul_right (hb g) _
      · simp only [hp, enorm_mul]
        congr 1
        simp [enorm]
    · rw [lintegral_mul_const' _ _ hM.ne]
      exact ENNReal.mul_lt_top iΨ.2 hM
  have e1 : ∫ g, (Ψ (π g) : ℂ) * w g ∂lam.bind κ = ∫ x, Ψ x * ∫ g, w g ∂κ x ∂lam := by
    have i2 := i1
    rw [Measure.comp_eq_comp_const_apply] at i2 ⊢
    rw [Kernel.integral_comp i2, Kernel.const_apply]
    refine integral_congr_ae (hae.mono ?_)
    rintro x ⟨g, rfl⟩
    simp only
    rw [hκ, integral_map (measurable_mul_const g).aemeasurable mu.aestronglyMeasurable,
      integral_map (measurable_mul_const g).aemeasurable hw.aestronglyMeasurable, ← integral_const_mul]
    exact integral_congr_ae ((exists_place_above₆ g).mono fun p hp => by simp only [hp])
  have lt : ∀ᵐ g ∂μ, ENNReal.ofReal (Real.exp (l g)) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have ee : (fun g => w g * (Real.exp (l g) * Ψ (π g) : ℝ)) =
      fun g => (ENNReal.ofReal (Real.exp (l g))).toReal • ((Ψ (π g) : ℂ) * w g) := by
    funext g
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]; push_cast; ring
  rw [ee, ← integrable_withDensity_iff_integrable_smul' m2 lt, ← integral_withDensity_eq_integral_toReal_smul m2 lt, e,
    integral_smul_measure, e1, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
  exact ⟨i1.smul_measure ENNReal.ofReal_ne_top, rfl⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.MirabolicUnfolding
