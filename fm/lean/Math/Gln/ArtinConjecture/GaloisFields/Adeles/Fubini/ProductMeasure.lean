import Gln.ArtinConjecture.GaloisFields.Adeles.Fubini.PushForward
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.haveILetI false
open NumberField MeasureTheory IsDedekindDomain Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicFubiniFiniteComponents

theorem measure_E0_lt_top {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [MeasurableSpace (ι → RamanujanSelberg.Ad K)]
    (K0 : Set (ι → InfiniteAdeleRing K)) (hK : IsCompact K0) (μ : Measure (ι → RamanujanSelberg.Ad K))
    [IsFiniteMeasureOnCompacts μ] : μ (E0 K0) < ⊤ := by
  have h : IsCompact (Set.univ.pi (fun a => ((fun z : ι → InfiniteAdeleRing K => z a) '' K0) ×ˢ
      {f : FiniteAdeleRing (𝓞 K) K | ∀ v, Valued.v (f v) ≤ 1}) : Set (ι → RamanujanSelberg.Ad K)) := isCompact_pi_image_prod_integral K0 hK
  exact lt_of_le_of_lt (measure_mono (E0_subset_pi K0)) h.measure_lt_top

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  [MeasurableSpace (ι → RamanujanSelberg.Ad K)] [BorelSpace (ι → RamanujanSelberg.Ad K)] [MeasurableSpace (ι → InfiniteAdeleRing K)]
  [BorelSpace (ι → InfiniteAdeleRing K)] [∀ w : RamanujanSelberg.Pl K, MeasurableSpace (ι → w.adicCompletion K)]
  [∀ w : RamanujanSelberg.Pl K, BorelSpace (ι → w.adicCompletion K)]

theorem main (μ : Measure (ι → RamanujanSelberg.Ad K)) (μi : Measure (ι → InfiniteAdeleRing K))
    (μw : ∀ w : RamanujanSelberg.Pl K, Measure (ι → w.adicCompletion K))
    (hμ : μ.IsAddHaarMeasure) (hi : μi.IsAddHaarMeasure)
    (hw : ∀ w, (μw w).IsAddHaarMeasure ∧ μw w {x | ∀ a, Valued.v (x a) ≤ 1} = 1) :
    ∃ κ : NNReal, 0 < κ ∧ ∀ T : Finset (RamanujanSelberg.Pl K),
      (μ.restrict (IntegralOffFinset T)).map (pr T) = κ • μi.prod (Measure.pi fun w : T => μw w.1) ∧
      Measurable (pr T : (ι → RamanujanSelberg.Ad K) → PartialAdelicVectors K ι T) := by
  haveI := hμ
  haveI := hi
  haveI : ∀ w, (μw w).IsAddHaarMeasure := fun w => (hw w).1
  obtain ⟨K0, hK0c, hK0n⟩ := exists_compact_mem_nhds (0 : ι → InfiniteAdeleRing K)
  have hK0m : MeasurableSet K0 := hK0c.isClosed.measurableSet
  have h0int : (0 : ι → InfiniteAdeleRing K) ∈ interior K0 := mem_interior_iff_mem_nhds.2 hK0n
  have hiK0 : μi K0 ≠ 0 :=
    (lt_of_lt_of_le (isOpen_interior.measure_pos μi ⟨0, h0int⟩) (measure_mono interior_subset)).ne'
  have hiK0' : μi K0 ≠ ⊤ := hK0c.measure_lt_top.ne
  have hmeasureLtTop : μ (E0 K0) < ⊤ := measure_E0_lt_top K0 hK0c μ
  have hmeasurePos : 0 < μ (E0 K0) := by
    refine lt_of_lt_of_le ((isOpen_interior_integral_subset_E0 K0).1.measure_pos μ ⟨0, ?_⟩) (measure_mono (isOpen_interior_integral_subset_E0 K0).2)
    refine ⟨show (0 : ι → InfiniteAdeleRing K) ∈ interior K0 from h0int, fun a w => ?_⟩
    show Valued.v (0 : w.adicCompletion K) ≤ 1
    simp
  have key : ∀ T : Finset (RamanujanSelberg.Pl K), ∃ c : NNReal,
      nu T μ = c • μi.prod (Measure.pi fun w : T => μw w.1) ∧ (c : ENNReal) * μi K0 = μ (E0 K0) := by
    intro T
    haveI := nu_inv T μ
    haveI : IsFiniteMeasureOnCompacts (nu T μ) := ⟨fun C hC => by
      refine measure_lt_top_of_isCompact_of_isAddLeftInvariant
        (interior K0 ×ˢ Set.univ.pi fun w : T => IntegralVectorsAt ι w.1) ?_ ⟨0, ?_⟩ ?_ hC
      · exact isOpen_interior.prod (isOpen_set_pi Set.finite_univ fun w _ => isOpen_Ob w.1)
      · exact ⟨h0int, fun w _ a => by simp⟩
      · refine (lt_of_le_of_lt (measure_mono (Set.prod_mono interior_subset le_rfl)) ?_).ne
        rw [nu_box T μ K0 hK0m]
        exact hmeasureLtTop⟩
    haveI := Measure.prod.instIsAddHaarMeasure μi (Measure.pi fun w : T => μw w.1)
    have e := Measure.isAddLeftInvariant_eq_smul (nu T μ) (μi.prod (Measure.pi fun w : T => μw w.1))
    refine ⟨_, e, ?_⟩
    have h := congrArg (fun m : Measure (PartialAdelicVectors K ι T) => m (K0 ×ˢ Set.univ.pi fun w : T => IntegralVectorsAt ι w.1)) e
    rw [nu_box T μ K0 hK0m, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.prod_prod, Measure.pi_pi] at h
    have h1 : ∏ w : T, μw w.1 (IntegralVectorsAt ι w.1) = 1 := Finset.prod_eq_one fun w _ => (hw w.1).2
    rw [h1, mul_one] at h
    exact h.symm
  choose c hc1 hc2 using key
  refine ⟨c ∅, ?_, fun T => ⟨?_, measurable_pr T⟩⟩
  · refine pos_iff_ne_zero.2 fun h0 => ?_
    have h := hc2 ∅
    rw [h0, ENNReal.coe_zero, zero_mul] at h
    exact hmeasurePos.ne h
  · have hT : c T = c ∅ := by
      have h := (hc2 T).trans (hc2 ∅).symm
      exact ENNReal.coe_inj.1 ((ENNReal.mul_left_inj hiK0 hiK0').1 h)
    rw [← hT]
    exact hc1 T

end ArtinGaloisProofs.AdelicFubiniFiniteComponents
