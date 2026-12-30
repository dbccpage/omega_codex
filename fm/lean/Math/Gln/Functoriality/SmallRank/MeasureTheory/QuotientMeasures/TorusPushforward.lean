import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped ENNReal NNReal
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {N : Subgroup H}
  {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
  [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
theorem sec_left (hN : IsClosed (N : Set H)) {μ : Measure H} [μ.IsHaarMeasure] {l : Measure N} [l.IsHaarMeasure]
    [l.IsMulRightInvariant] {ν : Measure H} (h : L1.Q μ l ν) {τ : H} {c : ℝ≥0∞}
    (hc : ∀ φ : H → ℝ≥0∞, Measurable φ → ∫⁻ u : N, φ (τ⁻¹ * u.1 * τ) ∂l = c * ∫⁻ u : N, φ u.1 ∂l) {F : H → ℝ≥0∞}
    (mF : Measurable F) (hi : ∀ u ∈ N, ∀ g, F (u * g) = F g) (hi' : ∀ u ∈ N, ∀ g, F (τ * (u * g)) = F (τ * g)) :
    ∫⁻ g, F (τ * g) ∂ν = c * ∫⁻ g, F g ∂ν := by
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup hN
  obtain ⟨β, b1, b2⟩ := WhittakerFunctionals.inBruhat H N hN l inferInstance inferInstance
  have mb : Measurable fun h => (β h : ℝ≥0∞) := b1.measurable.coe_nnreal_ennreal
  calc ∫⁻ g, F (τ * g) ∂ν = ∫⁻ g, (β g : ℝ≥0∞) * F (τ * g) ∂μ := (L1.sec_lint h mb (by fun_prop) b2 hi').symm
    _ = ∫⁻ g, (β (τ⁻¹ * g) : ℝ≥0∞) * F g ∂μ := by
        rw [← lintegral_mul_left_eq_self (fun g => (β (τ⁻¹ * g) : ℝ≥0∞) * F g) τ]; simp
    _ = _ := by
        rw [h _ (by fun_prop), ← lintegral_const_mul _ mF]
        refine lintegral_congr fun x => ?_
        simp only [hi _ (Subtype.prop _)]
        rw [lintegral_mul_const _ (by fun_prop)]
        have := hc (fun g => β (g * (τ⁻¹ * x))) (by fun_prop)
        simp only [mul_assoc, mul_inv_cancel_left, b2, mul_one] at this
        rw [this]
def Push (ν : Measure H) (p : H → T) (wt : T → ℝ≥0) (η : Measure T) (c : ℝ) : Prop := ∀ F : T → ℂ, Measurable F →
  ∫ g, (wt (p g) : ℂ) * F (p g) ∂ν = c * ∫ q, F q ∂η ∧ (Integrable (fun g => (wt (p g) : ℂ) * F (p g)) ν ↔ Integrable F η)
theorem push {mN : MeasurableSpace N} [BorelSpace N] (hN : IsClosed (N : Set H)) {μ : Measure H} [μ.IsHaarMeasure]
    {l : Measure N} [l.IsHaarMeasure] [l.IsMulRightInvariant] {ν : Measure H}
    (h : ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν) {p : H → T} (pc : Continuous p)
    (pN : ∀ u ∈ N, ∀ g, p (u * g) = p g) (wt : T →* ℝ≥0) (wc : Continuous wt)
    (tor : ∀ q, ∃ τ, (∀ g, p (τ * g) = q * p g) ∧
      ∀ φ : H → ℝ≥0∞, Measurable φ → ∫⁻ u : N, φ (τ⁻¹ * u.1 * τ) ∂l = wt q * ∫⁻ u : N, φ u.1 ∂l)
    (pr : ∀ C, IsCompact C → ∃ C', IsCompact C' ∧ p ⁻¹' C ⊆ L1.sat N C') (η : Measure T) [η.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ Push ν p wt η c := by
  obtain rfl : mN = Subtype.instMeasurableSpace :=
    (BorelSpace.measurable_eq (α := N)).trans (Subtype.borelSpace (N : Set H)).measurable_eq.symm
  have pm := pc.measurable
  have wm : Measurable fun q => (wt q : ℝ≥0∞) := wc.measurable.coe_nnreal_ennreal
  have w0 : ∀ q, wt q ≠ 0 := fun q => ((Group.isUnit q).map wt).ne_zero
  let lam := (ν.map p).withDensity fun q => wt q
  have li : ∀ F : T → ℝ≥0∞, Measurable F → ∫⁻ q, F q ∂lam = ∫⁻ g, wt (p g) * F (p g) ∂ν := fun F mF => by
    rw [lintegral_withDensity_eq_lintegral_mul _ wm mF, lintegral_map (wm.mul mF) pm]; rfl
  have i1 : lam.IsMulLeftInvariant := ⟨fun q => Measure.ext_of_lintegral _ fun F mF => by
    obtain ⟨τ, a, b⟩ := tor q
    have := sec_left hN h b (F := fun g => wt (p g) * F (p g)) (by fun_prop) (fun u hu g => by rw [pN u hu])
      fun u hu g => by rw [a, a, pN u hu]
    simp only [a, map_mul, ENNReal.coe_mul, mul_assoc] at this
    rw [lintegral_const_mul _ (by fun_prop), ENNReal.mul_right_inj (by simpa using w0 q) ENNReal.coe_ne_top] at this
    rw [lintegral_map mF (by fun_prop), li _ (by fun_prop), li _ mF, this]⟩
  have i2 : IsFiniteMeasureOnCompacts lam := ⟨fun C hC => by
    obtain ⟨C', a, b⟩ := pr C hC
    obtain ⟨B, hB⟩ := (hC.image wc).bddAbove
    rw [← lintegral_indicator_one hC.measurableSet, li _ (measurable_one.indicator hC.measurableSet)]
    refine (lintegral_mono (g := (L1.sat N C').indicator fun _ => (B : ℝ≥0∞)) fun g => ?_).trans_lt ?_
    · by_cases e : p g ∈ C
      · simpa [e, b e] using hB ⟨_, e, rfl⟩
      · simp [e]
    · rw [lintegral_indicator_const (L1.sat_closed hN a).measurableSet]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (L1.sec_fin hN h a)⟩
  have e := Measure.isMulLeftInvariant_eq_smul lam η
  generalize Measure.haarScalarFactor lam η = c at e
  have c0 : c ≠ 0 := by
    rintro rfl
    have z := li 1 measurable_one
    rw [e, zero_smul, lintegral_zero_measure, eq_comm, lintegral_eq_zero_iff (by fun_prop)] at z
    have := L1.sec_pos h isOpen_univ univ_nonempty
    refine this.ne' (measure_mono_null (fun g _ => ?_) z)
    simpa using w0 (p g)
  refine ⟨c, NNReal.coe_pos.2 c0.bot_lt, fun F mF => ⟨?_, ?_⟩⟩
  · have := integral_withDensity_eq_integral_smul (μ := ν.map p) wc.measurable F
    rw [integral_map pm.aemeasurable (f := fun x => wt x • F x) (wc.measurable.smul mF).aestronglyMeasurable] at this
    rw [← Complex.real_smul, ← NNReal.smul_def, ← integral_smul_nnreal_measure, ← e, this]
    simp [NNReal.smul_def]
  · rw [← integrable_smul_measure (μ := η) (c := c) (by simpa using c0) ENNReal.coe_ne_top, ← ENNReal.smul_def, ← e,
      integrable_withDensity_iff_integrable_smul wc.measurable,
      integrable_map_measure (g := fun x => wt x • F x) (wc.measurable.smul mF).aestronglyMeasurable pm.aemeasurable]
    simp [NNReal.smul_def, Function.comp_def]
end RankinSelbergTheory.ArchimedeanUnfolding₂
