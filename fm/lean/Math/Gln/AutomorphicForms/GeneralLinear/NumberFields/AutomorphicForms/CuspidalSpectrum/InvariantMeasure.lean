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

namespace CuspidalInvariantMeasure
open GeneralLinearForms.GodementJacquet.ScalarRationalMembership (dia_mem_ZG rat_mem)
omit [AdeleTopologyProperties k] in
theorem desc {Y : Type} {F : G k n → Y} (h1 : IsInvariantRationalUnipotentFromRow n F) (h2 : ∀ z g, F (blockScalarDiagonal n z * g) = F g) (g : G k n) : F (pr g).out⁻¹ = F g := by
  classical
  have := MultOne.inv.desc (F := fun x => if F x = F g then (1 : ℂ) else 0) (fun γ x e => by simp only [h1 γ x e])
    (fun z x => by simp only [h2 z x]) g⁻¹
  rw [inv_inv, if_pos rfl] at this
  by_contra h
  exact zero_ne_one ((if_neg h).symm.trans this)

theorem meas (h1 : St_cl k n) {Y : Type} [MeasurableSpace Y] {F : G k n → Y} (h : IsMeasurableCentralInvariant F) :
    Measurable fun y : G k n ⧸ RationalTimesCentre k n => F y.out⁻¹ := fun S hS => h1.2 _ (by
  have : (fun g => F (pr g).out⁻¹) = F := funext (desc h.2.1 h.2.2)
  show MeasurableSet ((fun g => F (pr g).out⁻¹) ⁻¹' S)
  rw [this]; exact h.1 hS)

theorem mpr : Measurable (pr : G k n → _) := (QuotientGroup.continuous_mk.comp continuous_inv).measurable

theorem prob (hn : 0 < n) : IsProbabilityMeasure (m1 k n) := by
  have fin := (slice_measure_integration k n hn).1
  have hpos : mu0 k n Set.univ ≠ 0 := fun h0 => by
    have h1 := (s_KernelsHeckeCharacters_St_sa2 k n (fun _ => 0) 1 hn continuous_const (fun _ _ _ => rfl) (fun _ _ => rfl)
      (integrable_zero _ _ _) (fun _ _ _ => rfl) (fun _ _ => rfl)).2.1 (by rw [Measure.measure_univ_eq_zero.1 h0, integral_zero_measure])
    have h2 := congrArg (fun f : RankinSelbergDefinitions.AdelicBoundedContinuous k n => f 1) h1
    simp at h2
  exact ⟨by rw [m1, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]⟩

theorem right (hn : 0 < n) (F : G k n → ℝ≥0∞) (h : IsMeasurableCentralInvariant F) (y : G k n) : ∫⁻ g, F (g * y) ∂m1 k n = ∫⁻ g, F g ∂m1 k n := by
  rw [m1, lintegral_smul_measure, lintegral_smul_measure,
    (((slice_measure_integration k n hn).2 F h.1 h.2.1).1 fun x g => h.2.2 _ g).2 y]

theorem isInvariant_map_quotient_measure (hn : 0 < n) : IsInvariant ((m1 k n).map pr) := by
  have := prob (k := k) hn
  have hφ := mpr (k := k) (n := n)
  have hφl : ∀ h ∈ RationalTimesCentre k n, ∀ g, pr (h * g) = pr g := by
    intro h hh g
    rw [pr, _root_.mul_inv_rev]
    exact QuotientGroup.mk_mul_of_mem _ (inv_mem hh)
  have hφr : ∀ (c g : G k n), pr (g * c⁻¹) = c • pr g := by
    intro c g
    rw [pr, pr, _root_.mul_inv_rev, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul]
  refine ⟨⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ⟨fun c s hs' => ?_⟩⟩
  have hs2 : MeasurableSet ((fun x => c • x) ⁻¹' s) := (continuous_const_smul c).measurable hs'
  rw [Measure.map_apply hφ hs2, Measure.map_apply hφ hs', ← lintegral_indicator_one (hφ hs2), ← lintegral_indicator_one (hφ hs')]
  have hl : ∀ h ∈ RationalTimesCentre k n, ∀ g, (pr ⁻¹' s).indicator (1 : G k n → ℝ≥0∞) (h * g) = (pr ⁻¹' s).indicator 1 g := fun h hh g => by
    show s.indicator (fun _ => (1 : ℝ≥0∞)) (pr (h * g)) = s.indicator (fun _ => (1 : ℝ≥0∞)) (pr g)
    rw [hφl h hh g]
  rw [← right hn _ ⟨measurable_one.indicator (hφ hs'), fun γ g _ => hl _ (rat_mem n γ) g, fun x g => hl _ (dia_mem_ZG n _) g⟩ c⁻¹]
  refine lintegral_congr fun g => ?_
  show s.indicator (fun _ => (1 : ℝ≥0∞)) (c • pr g) = s.indicator (fun _ => (1 : ℝ≥0∞)) (pr (g * c⁻¹))
  rw [hφr c g]

open scoped Pointwise in
theorem bound {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [SigmaCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (ν m : Measure H) [SFinite ν] [ν.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ν]
    [IsProbabilityMeasure m] (C : Set H) (hC : IsCompact C) : ∃ c < ∞, ∀ F : H → ℝ≥0∞, Measurable F →
      (∀ y, ∫⁻ g, F (g * y) ∂m = ∫⁻ g, F g ∂m) → ∫⁻ g in C, F g ∂ν ≤ c * ∫⁻ g, F g ∂m := by
  obtain ⟨j, hj⟩ : ∃ j, m (compactCovering H j) ≠ 0 := by
    by_contra h
    push Not at h
    have := measure_iUnion_null h
    rw [iUnion_compactCovering, measure_univ] at this
    exact one_ne_zero this
  have h0 := isCompact_compactCovering H j
  generalize compactCovering H j = C₀ at hj h0
  have h' : IsCompact (C₀⁻¹ * C) := h0.inv.mul hC
  refine ⟨(m C₀)⁻¹ * ν (C₀⁻¹ * C), ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hj)) h'.measure_lt_top, fun F hF hr => ?_⟩
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv hj (measure_ne_top _ _)]
  calc m C₀ * ∫⁻ g in C, F g ∂ν = ∫⁻ _x in C₀, ∫⁻ g in C, F g ∂ν ∂m := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in C₀, ∫⁻ y in C₀⁻¹ * C, F (x * y) ∂ν ∂m := by
      refine setLIntegral_mono' h0.measurableSet fun x hx => ?_
      rw [← lintegral_indicator hC.measurableSet, ← lintegral_indicator h'.measurableSet, ← lintegral_mul_left_eq_self _ x]
      refine lintegral_mono fun y => ?_
      by_cases hy : x * y ∈ C
      · have : y ∈ C₀⁻¹ * C := ⟨x⁻¹, Set.inv_mem_inv.2 hx, _, hy, inv_mul_cancel_left _ _⟩
        simp only [Set.indicator_of_mem hy, Set.indicator_of_mem this, le_refl]
      · simp only [Set.indicator_of_notMem hy, zero_le]
    _ ≤ ∫⁻ x, ∫⁻ y in C₀⁻¹ * C, F (x * y) ∂ν ∂m := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in C₀⁻¹ * C, ∫⁻ x, F (x * y) ∂m ∂ν := lintegral_lintegral_swap (hF.comp (measurable_fst.mul measurable_snd)).aemeasurable
    _ = _ := by simp only [hr]; rw [setLIntegral_const, mul_comm]
end CuspidalInvariantMeasure

theorem quotientProbabilityMeasure_of_isInvariant (hn : 0 < n) (hμ : IsInvariant μ) (h1 : St_cl k n) : QuotientProbabilityMeasure μ := by
  obtain rfl := MultOne.inv.uniq hμ (CuspidalInvariantMeasure.isInvariant_map_quotient_measure hn)
  have hp := CuspidalInvariantMeasure.prob (k := k) hn
  have hφ := CuspidalInvariantMeasure.mpr (k := k) (n := n)
  refine ⟨hp, Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self.trans Measure.restrict_le_self)), fun F h => ⟨?_, CuspidalInvariantMeasure.right hn F h⟩, fun F h => ?_, fun C hC => ?_⟩
  · rw [lintegral_map (CuspidalInvariantMeasure.meas h1 h) hφ]
    simp only [CuspidalInvariantMeasure.desc h.2.1 h.2.2]
  · have hm := (CuspidalInvariantMeasure.meas h1 h).aestronglyMeasurable (μ := (m1 k n).map pr)
    rw [integrable_map_measure hm hφ.aemeasurable, integral_map hφ.aemeasurable hm]
    simp only [Function.comp_def, CuspidalInvariantMeasure.desc h.2.1 h.2.2]
    exact ⟨id, trivial⟩
  · obtain ⟨c, hc, h⟩ := CuspidalInvariantMeasure.bound Measure.haar (m1 k n) C hC
    exact ⟨c, hc, fun F hF => h F hF.1 (CuspidalInvariantMeasure.right hn F hF)⟩
end GeneralLinearForms.Spectrum
