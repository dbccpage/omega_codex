import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.ColumnMeanWeightsLattices

open MeasureTheory
open scoped ENNReal

namespace GeneralLinearForms.Proofs₂.UnfoldingColumnMean

section
variable {G H : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Group H]

theorem core (ρ : H →* G) (Γ Δ : Subgroup H) [Countable Γ] [Countable Δ] (hle : Δ ≤ Γ)
    (hn : ∀ γ ∈ Γ, ∀ δ ∈ Δ, γ * δ * γ⁻¹ ∈ Δ) (Z : Set G) (hZi : ∀ y ∈ Z, y⁻¹ ∈ Z)
    (hZc : ∀ γ ∈ Γ, ∀ y ∈ Z, ρ γ * y * (ρ γ)⁻¹ ∈ Z) (ν : Measure G) [SFinite ν] (hν : ∀ᵐ y ∂ν, y ∈ Z)
    (hr : ∀ δ ∈ Δ, ν.map (· * ρ δ) = ν) (hi : ν.map (·⁻¹) = ν)
    (hc : ∀ γ ∈ Γ, ν.map (fun y => (ρ γ)⁻¹ * y * ρ γ) = ν) (B D : Set G) (mB : MeasurableSet B) (mD : MeasurableSet D)
    (hB : ∀ y ∈ Z, ∃! δ : Δ, ρ δ * y ∈ B) (hD : ∀ g, ∃! γ : Γ, ρ γ * g ∈ D)
    (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ]
    (hq : ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ g in D, ∑' γ : Γ, f (ρ γ * g) ∂μ)
    (h1 : ν B = 1) (f : G → ℝ≥0∞) (mf : Measurable f) (hf : ∀ γ ∈ Γ, ∀ g, f (ρ γ * g) = f g) :
    ∫⁻ g in D, ∫⁻ y in B, f (y * g) ∂ν ∂μ = ∫⁻ g in D, f g ∂μ := by
  have mb : Measurable (B.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator mB
  have mw : Measurable (D.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator mD
  have mW : Measurable fun g => ∫⁻ y, B.indicator 1 y * D.indicator 1 (y⁻¹ * g) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun z : G × G => B.indicator (1 : G → ℝ≥0∞) z.2 * D.indicator 1 (z.2⁻¹ * z.1))
      (by fun_prop)
  calc ∫⁻ g in D, ∫⁻ y in B, f (y * g) ∂ν ∂μ
      = ∫⁻ g, ∫⁻ y, D.indicator 1 g * (B.indicator 1 y * f (y * g)) ∂ν ∂μ := by
        rw [lint_ind μ mD]
        congr with g
        rw [lint_ind ν mB, lintegral_const_mul _ (by fun_prop)]
    _ = ∫⁻ y, ∫⁻ g, D.indicator 1 g * (B.indicator 1 y * f (y * g)) ∂μ ∂ν :=
        lintegral_lintegral_swap (f := fun g y => D.indicator (1 : G → ℝ≥0∞) g * (B.indicator 1 y * f (y * g)))
          (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
    _ = ∫⁻ y, ∫⁻ g, D.indicator 1 (y⁻¹ * g) * (B.indicator 1 y * f g) ∂μ ∂ν := by
        congr with y
        rw [← lintegral_mul_left_eq_self (fun g => D.indicator (1 : G → ℝ≥0∞) (y⁻¹ * g) * (B.indicator 1 y * f g)) y]
        simp only [inv_mul_cancel_left]
    _ = ∫⁻ g, ∫⁻ y, D.indicator 1 (y⁻¹ * g) * (B.indicator 1 y * f g) ∂ν ∂μ :=
        lintegral_lintegral_swap (f := fun y g => D.indicator (1 : G → ℝ≥0∞) (y⁻¹ * g) * (B.indicator 1 y * f g))
          (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
    _ = ∫⁻ g, f g * ∫⁻ y, B.indicator 1 y * D.indicator 1 (y⁻¹ * g) ∂ν ∂μ := by
        congr with g
        rw [← lintegral_const_mul _ (by fun_prop)]
        congr with y
        ring
    _ = ∫⁻ g in D, ∑' γ : Γ, f (ρ γ * g) * ∫⁻ y, B.indicator 1 y * D.indicator 1 (y⁻¹ * (ρ γ * g)) ∂ν ∂μ :=
        hq _ (mf.mul mW)
    _ = ∫⁻ g in D, f g ∂μ := by
        congr with g
        simp_rw [hf _ (Subtype.prop _)]
        rw [ENNReal.tsum_mul_left, tsum_lintegral_indicator_eq_measure ρ Γ Δ hle hn Z hZi hZc ν hν hr hi hc B D mB mD hB hD g, h1, mul_one]
end

theorem map_eq_and_integral_eq_of_lintegral_indicator {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (m' : Measure Y) (a : X → ℂ) (b : Y → ℂ)
    (ma : Measurable a) (mb : Measurable b)
    (h : ∀ s : Set ℂ, MeasurableSet s → ∫⁻ x, s.indicator 1 (a x) ∂m = ∫⁻ y, s.indicator 1 (b y) ∂m') :
    m.map a = m'.map b ∧ ∫ x, a x ∂m = ∫ y, b y ∂m' := by
  have e : m.map a = m'.map b := Measure.ext fun s hs => by
    rw [Measure.map_apply ma hs, Measure.map_apply mb hs, ← lintegral_indicator_one (ma hs), ← lintegral_indicator_one (mb hs)]
    exact h s hs
  refine ⟨e, ?_⟩
  have i1 := integral_map (μ := m) ma.aemeasurable (f := fun z : ℂ => z) aestronglyMeasurable_id
  have i2 := integral_map (μ := m') mb.aemeasurable (f := fun z : ℂ => z) aestronglyMeasurable_id
  rw [← i1, ← i2, e]

theorem cplx {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (m' : Measure Y) [SFinite m] [SFinite m']
    (F : X → ℂ) (K : X → Y → ℂ) (mF : Measurable F) (mK : Measurable K.uncurry)
    (h : ∀ s : Set ℂ, MeasurableSet s → ∫⁻ x, ∫⁻ y, s.indicator 1 (K x y) ∂m' ∂m = ∫⁻ x, s.indicator 1 (F x) ∂m)
    (iF : Integrable F m) : ∫ x, ∫ y, K x y ∂m' ∂m = ∫ x, F x ∂m := by
  obtain ⟨e, e'⟩ := map_eq_and_integral_eq_of_lintegral_indicator (m.prod m') m K.uncurry F mK mF fun s hs => by
    have := lintegral_prod (μ := m) (ν := m') (fun z => s.indicator (1 : ℂ → ℝ≥0∞) (K.uncurry z))
      (Measurable.aemeasurable ((measurable_one.indicator hs).comp mK))
    rw [this]
    exact h s hs
  have iK : Integrable K.uncurry (m.prod m') := by
    have := (integrable_map_measure (μ := m) (f := F) (g := fun z : ℂ => z) aestronglyMeasurable_id mF.aemeasurable).2 iF
    rw [← e] at this
    exact (integrable_map_measure (f := K.uncurry) (g := fun z : ℂ => z) aestronglyMeasurable_id mK.aemeasurable).1 this
  rw [← e', integral_prod _ iK]
  rfl

end GeneralLinearForms.Proofs₂.UnfoldingColumnMean
