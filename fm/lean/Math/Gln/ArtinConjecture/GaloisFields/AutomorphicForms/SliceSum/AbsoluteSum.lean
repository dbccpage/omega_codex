import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.Measurability
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SliceSumConvergence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sv

section
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem W_nonneg (K : ℝ) (x : RamanujanSelberg.G k r) : 0 ≤ SliceArchWeight K x := by
  unfold SliceArchWeight
  refine Finset.prod_nonneg fun w _ => Real.rpow_nonneg ?_ _
  unfold ArtinGalois.KA.entrywiseNorm
  exact add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)

theorem lintegral_enorm_slice_sum_ne_top {N : ℕ} (g : GlobalChoices k) (r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M K : ℝ) (A : ValuationSlice k → ℝ) (R : ValuationSlice k → ℕ)
    (Th : ValuationSlice k → ℝ≥0∞)
    (hpt : ∀ t x, slice g N r Φ M t x ≠ 0 → x ∈ SliceBoundedDenominatorSet (R t) ∧ ‖slice g N r Φ M t x‖ ≤ A t * SliceArchWeight K x)
    (hth : ∀ t, ∫⁻ u in (g.Z r).DU, SliceThetaMajorant (g.Z r) K (R t) u.1 ∂(g.Z r).μU ≤ Th t)
    (hsum : ∑' t, ENNReal.ofReal (A t) * Th t ≠ ⊤) :
    ∫⁻ p : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r, ∑' q : ValuationSlice k × RationalGeneralLinear k r, ‖slice g N r Φ M q.1 (p.2.1⁻¹ * q.2.1 * p.1.1)‖ₑ
      ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) ≠ ⊤ := by
  have hfm : IsFiniteMeasure ((g.Z r).μU.restrict (g.Z r).DU) :=
    ⟨by rw [Measure.restrict_apply_univ, (g.Z r).one]; exact ENNReal.one_lt_top⟩
  have hsf : SFinite ((g.Z r).μU.restrict (g.Z r).DU) :=
    @MeasureTheory.instSFiniteOfSigmaFinite _ _ _ (@MeasureTheory.IsFiniteMeasure.toSigmaFinite _ _ _ hfm)
  set G : ValuationSlice k → AdelicUpperUnipotent k r × AdelicUpperUnipotent k r → RationalGeneralLinear k r → ℝ≥0∞ := fun t p a => ENNReal.ofReal (SliceArchWeight K (p.2.1⁻¹ * a.1 * p.1.1) *
    (if p.2.1⁻¹ * a.1 * p.1.1 ∈ SliceBoundedDenominatorSet (R t) then 1 else 0)) with hG
  have hGm : ∀ t a, Measurable fun p => G t p a := fun t a =>
    ((meas_W K).mul (Measurable.ite (meas_E (R t)) measurable_const measurable_const)).ennreal_ofReal.comp (meas_trans a)
  have hGs : ∀ t, Measurable fun p => ∑' a, G t p a := fun t => Measurable.ennreal_tsum fun a => hGm t a
  have hpw : ∀ t p a, ‖slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1)‖ₑ ≤ ENNReal.ofReal (A t) * G t p a := by
    intro t p a
    by_cases h : slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1) = 0
    · rw [h, enorm_zero]; exact bot_le
    obtain ⟨hE, hb⟩ := hpt t _ h
    have hW := W_nonneg K (p.2.1⁻¹ * a.1 * p.1.1)
    have hA : 0 ≤ A t := by
      by_contra hA
      push_neg at hA
      have : A t * SliceArchWeight K (p.2.1⁻¹ * a.1 * p.1.1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA.le hW
      exact h (norm_eq_zero.1 (le_antisymm (hb.trans this) (norm_nonneg _)))
    simp only [hG, if_pos hE, mul_one]
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal hb
  have hint : ∀ t, ∫⁻ p, ∑' a, G t p a ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) ≤ Th t := by
    intro t
    rw [lintegral_prod _ (hGs t).aemeasurable]
    exact hth t
  refine ne_top_of_le_ne_top hsum ?_
  calc ∫⁻ p, ∑' q : ValuationSlice k × RationalGeneralLinear k r, ‖slice g N r Φ M q.1 (p.2.1⁻¹ * q.2.1 * p.1.1)‖ₑ
        ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU))
      = ∫⁻ p, ∑' t, ∑' a : RationalGeneralLinear k r, ‖slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1)‖ₑ
        ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) :=
          lintegral_congr fun p => ENNReal.tsum_prod (f := fun (t : ValuationSlice k) (a : RationalGeneralLinear k r) => ‖slice g N r Φ M t (p.2.1⁻¹ * a.1 * p.1.1)‖ₑ)
    _ ≤ ∫⁻ p, ∑' t, ENNReal.ofReal (A t) * ∑' a, G t p a
        ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) := by
          refine lintegral_mono fun p => ENNReal.tsum_le_tsum fun t => ?_
          rw [← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_le_tsum fun a => hpw t p a
    _ = ∑' t, ENNReal.ofReal (A t) * ∫⁻ p, ∑' a, G t p a
        ∂(((g.Z r).μU.restrict (g.Z r).DU).prod ((g.Z r).μU.restrict (g.Z r).DU)) := by
          rw [lintegral_tsum fun t => ((hGs t).const_mul _).aemeasurable]
          exact tsum_congr fun t => lintegral_const_mul _ (hGs t)
    _ ≤ ∑' t, ENNReal.ofReal (A t) * Th t := ENNReal.tsum_le_tsum fun t => by gcongr; exact hint t
end
end ArtinGaloisProofs.SliceSumConvergence
