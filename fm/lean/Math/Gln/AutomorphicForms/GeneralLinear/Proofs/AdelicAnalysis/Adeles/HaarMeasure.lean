import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdeleHaarMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : St_bas → St_box → St_sa → St_mu := by
  intro hbas hbox hsa k _ _ _
  have B := hbas k
  obtain ⟨-, -, ⟨R, hR⟩, hint, -, -⟩ := hsa k
  set μ₀ : Measure (Ad k) := Measure.addHaar with hμ₀
  have hpos : μ₀ (D0 k) ≠ 0 := by
    have h1 : 0 < μ₀ (interior (D0 k)) := isOpen_interior.measure_pos μ₀ hint
    exact (lt_of_lt_of_le h1 (measure_mono interior_subset)).ne'
  have hfin : μ₀ (D0 k) ≠ ⊤ := (lt_of_le_of_lt (measure_mono hR) (hbox k R).measure_lt_top).ne
  have hH : (muA k).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul μ₀ (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 hpos)
  refine ⟨hH, ?_, ?_⟩
  · show ((μ₀ (D0 k))⁻¹ • μ₀) (D0 k) = 1
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos hfin
  haveI := hH
  set I : Set (Ad k) := {x | IsIntegralAdele₂ x} with hI
  have hIm : MeasurableSet I := B.opn.isOpen.measurableSet
  have hpm : Measurable (pinf (k := k)) := B.cont.1.measurable
  set ν : Measure (EE k) := ((muA k).restrict I).map pinf with hν
  have hνapp : ∀ s, MeasurableSet s → ν s = muA k (pinf ⁻¹' s ∩ I) := fun s hs => by
    rw [hν, Measure.map_apply hpm hs, Measure.restrict_apply (hpm hs)]
  haveI : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    rw [hνapp K hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (hbox k r).measure_lt_top
    rintro x ⟨hx1, hx2⟩
    exact ⟨hr _ hx1, hx2⟩⟩
  haveI : ν.IsAddLeftInvariant := ⟨fun e => by
    have hadd : Measurable fun x : Ad k => infiniteInclusion e + x := (continuous_const.add continuous_id).measurable
    have hadd' : Measurable fun y : EE k => e + y := (continuous_const.add continuous_id).measurable
    have hpre : (fun x : Ad k => infiniteInclusion e + x) ⁻¹' I = I := by
      ext x
      show IsIntegralAdele₂ (infiniteInclusion e + x) ↔ IsIntegralAdele₂ x
      have : ∀ v, pv v (infiniteInclusion e + x) = pv v x := fun v => by rw [map_add, (B.infiniteEmbeddingComponents e).2 v, zero_add]
      simp only [IsIntegralAdele₂, this]
    have h1 : ((muA k).restrict I).map (fun x : Ad k => infiniteInclusion e + x) = (muA k).restrict I := by
      have h2 := Measure.restrict_map (μ := muA k) hadd hIm
      rw [hpre, map_add_left_eq_self] at h2
      exact h2.symm
    rw [hν, Measure.map_map hadd' hpm]
    have h3 : (fun y : EE k => e + y) ∘ pinf = pinf ∘ fun x : Ad k => infiniteInclusion e + x := by
      funext x
      simp only [Function.comp, map_add, (B.infiniteEmbeddingComponents e).1]
    rw [h3, ← Measure.map_map hpm hadd, h1]⟩
  have hpos' : ∀ U : Set (EE k), IsOpen U → U.Nonempty → ν U ≠ 0 := by
    intro U hU ⟨u, hu⟩
    rw [hνapp U hU.measurableSet]
    refine (IsOpen.measure_pos (muA k) ((hU.preimage B.cont.1).inter B.opn.isOpen) ⟨infiniteInclusion u, ?_, ?_⟩).ne'
    · show pinf (infiniteInclusion u) ∈ U
      rw [(B.infiniteEmbeddingComponents u).1]; exact hu
    · intro v
      rw [(B.infiniteEmbeddingComponents u).2 v, norm_zero]; exact zero_le_one
  haveI : ν.IsOpenPosMeasure := ⟨hpos'⟩
  haveI : ν.IsAddHaarMeasure := {}
  have heq := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure (EE k))
  have hc := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν (volume : Measure (EE k))
  refine ⟨(Measure.addHaarScalarFactor ν (volume : Measure (EE k)) : ℝ), by exact_mod_cast hc, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact heq

end GeneralLinearForms.Proofs₂.AdeleHaarMeasure
