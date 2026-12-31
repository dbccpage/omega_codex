import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace SquareIntegrableConstantTerms₂
open GeneralLinearForms.Proofs₂.AdelicCuspForms (meq Gam gam_rat uni_add uni_rat fullRank_subgroup_condition)
open GeneralLinearForms.RankinSelbergDefinitions (muP D0)
theorem ae_of_compact {H : Type} [TopologicalSpace H] [SigmaCompactSpace H] [MeasurableSpace H] {ν : Measure H} {P : H → Prop}
    (h : ∀ C, IsCompact C → ∀ᵐ g ∂ν.restrict C, P g) : ∀ᵐ g ∂ν, P g := by
  rw [← Measure.restrict_univ (μ := ν), ← iUnion_compactCovering H, ae_restrict_iUnion_iff]
  exact fun j => h _ (isCompact_compactCovering H j)

open scoped Pointwise in
theorem swap {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (m ν : Measure H) [SFinite m] [m.IsMulLeftInvariant] [IsProbabilityMeasure ν]
    {C₁ C : Set H} (h₁ : IsCompact C₁) (hC : IsCompact C) (hν : ∀ᵐ u ∂ν, u ∈ C₁) (F : H → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g in C, ∫⁻ u, F (u * g) ∂ν ∂m ≤ ∫⁻ g in C₁ * C, F g ∂m := by
  rw [lintegral_lintegral_swap (f := fun g u => F (u * g)) (hF.comp (measurable_snd.mul measurable_fst)).aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => ∫⁻ g in C₁ * C, F g ∂m) (hν.mono fun u hu => ?_)).trans (by simp)
  rw [← lintegral_indicator hC.measurableSet, ← lintegral_indicator (h₁.mul hC).measurableSet,
    ← lintegral_mul_left_eq_self ((C₁ * C).indicator _) u]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ C
  · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mul_mem_mul hu hy), le_refl]
  · simp only [Set.indicator_of_notMem hy, zero_le]

theorem lf (hη : IsUnitary η) {f : G k n → ℂ} (hf : IsSquareIntegrableAutomorphic η f) {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) : IsMeasurableCentralInvariant fun g => Φ ‖f g‖ₑ :=
  ⟨hΦ.comp hf.1.enorm, fun γ g e => by simp only [hf.2.1 γ g e], fun z g => by
    simp only [hf.2.2.1 z g, enorm_mul, ← ofReal_norm_eq_enorm (η z), hη.2.1, ENNReal.ofReal_one, one_mul]⟩

theorem bd (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (C : Set (G k n)) (hC : IsCompact C) :
    ∃ c < ∞, ∀ f : G k n → ℂ, IsSquareIntegrableAutomorphic η f → ∫⁻ g in C, ‖f g‖ₑ ∂Measure.haar ≤ c * eLpNorm f 2 (m1 k n) := by
  obtain ⟨c, hc, h⟩ := h2.2.2.2.2 C hC
  have := h2.1
  refine ⟨c, hc, fun f hf => (h _ (lf hη hf measurable_id)).trans (mul_le_mul_right ?_ _)⟩
  exact (eLpNorm_one_eq_lintegral_enorm hf.1.aestronglyMeasurable).symm.trans_le (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

theorem fd_on {ι : Type} [Fintype ι] (f : (ι → Ad k) → ℂ) (hf : ∀ (ξ : ι → k) x, f (AdelicAnalysis.ra ξ + x) = f x)
    (h0 : IntegrableOn f (Set.univ.pi fun _ => D0 k) (muP k ι)) (ν : Measure (ι → Ad k)) [ν.IsAddHaarMeasure]
    (D : Set (ι → Ad k)) (hD : IsAddFundamentalDomain (Gam k ι) D ν) : IntegrableOn f D ν := by
  have hav := adelicAnalysis_average_holds k ι
  have := hav.haar
  have e := Measure.isAddLeftInvariant_eq_smul ν (muP k ι)
  have hinv : ∀ (γ : Gam k ι) x, f (γ +ᵥ x) = f x := by
    intro γ x
    obtain ⟨ξ, hξ⟩ := gam_rat γ
    rw [AddSubgroup.vadd_def, vadd_eq_add, ← hξ, hf]
  have hE : IsAddFundamentalDomain (Gam k ι) (Set.univ.pi fun _ => D0 k) ν := by
    refine hav.dom.mono ?_
    rw [e]; exact Measure.smul_absolutelyContinuous
  rw [hD.integrableOn_iff hE hinv, e, IntegrableOn, Measure.restrict_smul]
  exact h0.smul_measure_nnreal

omit [AdeleTopologyProperties k] in
theorem per {f : G k n → ℂ} (hf : IsInvariantRationalUnipotentFromRow n f) (g : G k n) {i : ℕ} (ξ : Blk n i → k) (x : Blk n i → Ad k) :
    f (uni (AdelicAnalysis.ra ξ + x) * g) = f (uni x * g) := by
  rw [uni_add, mul_assoc, show uni (AdelicAnalysis.ra ξ) = RankinSelbergDefinitions.rat (uni ξ) from uni_rat ξ]
  exact hf _ _ (fullRank_subgroup_condition _)

theorem ex {ι : Type} [Fintype ι] {u : (ι → Ad k) → G k n} (hc : Continuous u) : ∃ (ν : Measure (G k n)) (C₁ : Set (G k n)),
    IsProbabilityMeasure ν ∧ IsCompact C₁ ∧ (∀ᵐ u ∂ν, u ∈ C₁) ∧ ∀ F : G k n → ℂ, Measurable F → ∫ y, F y ∂ν = RankinSelbergDefinitions.avg (fun x => F (u x)) ∧
      (Integrable F ν → IntegrableOn (fun x => F (u x)) (Set.univ.pi fun _ => D0 k) (muP k ι)) := by
  have hp := (adelicAnalysis_average_holds k ι).prob
  have hu := hc.measurable
  obtain ⟨R, hR⟩ := (adelic_analysis_strong_approximation k).2.2.1
  have h₁ := (isCompact_univ_pi fun _ : ι => adelic_analysis_box_statement k R).image hc
  exact ⟨((muP k ι).restrict (Set.univ.pi fun _ => D0 k)).map u, _,
    ⟨by rw [Measure.map_apply hu MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, h₁,
    (ae_map_iff hu.aemeasurable h₁.measurableSet).2 ((ae_restrict_mem (MeasurableSet.univ_pi fun _ => (adelic_analysis_strong_approximation k).2.1)).mono
      fun x hx => ⟨x, fun p _ => hR (hx p trivial), rfl⟩),
    fun F hF => ⟨integral_map hu.aemeasurable hF.aestronglyMeasurable, (integrable_map_measure hF.aestronglyMeasurable hu.aemeasurable).1⟩⟩
end SquareIntegrableConstantTerms₂

open SquareIntegrableConstantTerms₂ in
theorem constantTerms_of_isInvariant_isUnitary (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) : SquareIntegrableConstantTerms n η := by
  refine ⟨fun f hf => ⟨?_, fun h0 => ?_, fun y => ?_⟩, fun i => ?_⟩
  · refine locallyIntegrable_iff.2 fun C hC => ⟨hf.1.aestronglyMeasurable, ?_⟩
    obtain ⟨c, hc, h⟩ := bd hη h2 C hC
    exact (h f hf).trans_lt (ENNReal.mul_lt_top hc hf.2.2.2)
  · refine ae_of_compact fun C hC => ?_
    obtain ⟨c, hc, h⟩ := bd hη h2 C hC
    have := h f hf
    rw [eLpNorm_congr_ae h0, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff hf.1.enorm] at this
    exact this.mono fun g hg => enorm_eq_zero.1 hg
  · have hm : Measurable fun g => f (g * y) := hf.1.comp (measurable_mul_const y)
    have e : eLpNorm (fun g => f (g * y)) 2 (m1 k n) = eLpNorm f 2 (m1 k n) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.1.aestronglyMeasurable,
        (h2.2.2.1 _ (lf hη hf (measurable_id'.pow_const (2 : ℝ≥0∞).toReal))).2 y]
    exact ⟨⟨hm, fun γ g q => by simp only [mul_assoc, hf.2.1 γ _ q], fun z g => by simp only [mul_assoc, hf.2.2.1 z _],
      e.trans_lt hf.2.2.2⟩, e⟩
  · obtain ⟨ν, C₁, hq, h₁, hν, hi⟩ := ex (Proofs₂.FourierCoefficientFourthPart.cont_uni (k := k) (n := n) (i := i))
    have hb : ∀ C : Set (G k n), IsCompact C → ∃ c < ∞, ∀ f : G k n → ℂ, IsSquareIntegrableAutomorphic η f →
        ∫⁻ g in C, ∫⁻ u, ‖f (u * g)‖ₑ ∂ν ∂Measure.haar ≤ c * eLpNorm f 2 (m1 k n) := fun C hC => by
      obtain ⟨c, hc, h⟩ := bd hη h2 _ (h₁.mul hC)
      exact ⟨c, hc, fun f hf => (swap Measure.haar ν h₁ hC hν _ hf.1.enorm).trans (h f hf)⟩
    refine ⟨ν, hq, fun f hf g => (hi _ (hf.comp (measurable_mul_const g))).1.symm, fun f hf => ?_, hb⟩
    have h3 : ∀ᵐ g ∂Measure.haar, ∫⁻ u, ‖f (u * g)‖ₑ ∂ν < ∞ := ae_of_compact fun C hC => by
      obtain ⟨c, hc, h⟩ := hb C hC
      exact ae_lt_top (Measurable.lintegral_prod_right (f := fun g u => ‖f (u * g)‖ₑ)
        (hf.1.enorm.comp (measurable_snd.mul measurable_fst))) ((h f hf).trans_lt (ENNReal.mul_lt_top hc hf.2.2.2)).ne
    refine h3.mono fun g hg => ?_
    have hm : Measurable fun u => f (u * g) := hf.1.comp (measurable_mul_const g)
    have hI : Integrable (fun u => f (u * g)) ν := ⟨hm.aestronglyMeasurable, hg⟩
    refine ⟨hI, ?_⟩
    unfold IsCell
    rw [Proofs₂.AdelicCuspForms.meq]
    rintro ν' D ⟨_, hD⟩
    exact fd_on _ (per hf.2.1 g) ((hi _ hm).2 hI) ν' D hD
end GeneralLinearForms.Spectrum
