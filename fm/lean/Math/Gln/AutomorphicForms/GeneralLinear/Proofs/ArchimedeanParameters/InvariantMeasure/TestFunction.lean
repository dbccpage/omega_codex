import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.FiniteIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantMeasureTestFunction
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding

theorem main : ArchimedeanParameters.ArchimedeanGLProductIdentification → ReductionTheory.St_mod → ReductionTheory.St_vol → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → AdelicAnalysis.St_cmp → ExistsPositiveIntegralTestFunction := by
  intro hS hmod hvol hiw hcmp k _ _ _ 𝕜 _ _ _ ι _ A μ hμ m ν M hν hM
  have C := hcmp k m
  have hSm : MeasurableSet (UnipotentSaturatedNeighbourhood M : Set (G k m)) := (open_S C M).measurableSet
  have hF : ∀ g, (UnipotentSaturatedNeighbourhood M).indicator (1 : G k m → ℝ≥0∞) g ≠ 0 ↔ g ∈ UnipotentSaturatedNeighbourhood M := fun g => by simp [Set.indicator_apply]
  have hcg : ∀ g g', (g ∈ UnipotentSaturatedNeighbourhood M ↔ g' ∈ UnipotentSaturatedNeighbourhood M) →
      (UnipotentSaturatedNeighbourhood M).indicator (1 : G k m → ℝ≥0∞) g = (UnipotentSaturatedNeighbourhood M).indicator (1 : G k m → ℝ≥0∞) g' := by
    intro g g' h
    by_cases hg : g' ∈ UnipotentSaturatedNeighbourhood M
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (h.2 hg)]; rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt h.1 hg)]
  have hint : ∫⁻ g, (UnipotentSaturatedNeighbourhood M).indicator (1 : G k m → ℝ≥0∞) g ∂qm k m 0 = qm k m 0 (UnipotentSaturatedNeighbourhood M) := lintegral_indicator_one hSm
  have h1 : (1 : G k m) ∈ UnipotentSaturatedNeighbourhood M := V_sub M (near_V C (ε := 0) (by norm_num)
    ⟨by simp, fun v _ => map_one _, fun v => by simp [one_mem]⟩)
  refine ⟨(UnipotentSaturatedNeighbourhood M).indicator 1, measurable_one.indicator hSm, fun y g hy => hcg _ _ (inv_S M hy.1 g),
    fun g hg => dec ((hF g).1 hg), fun x σ hσ => hcg _ _ (S_near C _ σ hσ), ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, A', hc, h⟩ := hvol k m
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity))
      ((h (1 / 4) M (by norm_num) (by norm_num) hM).2.2 _ (measurable_one.indicator hSm)
        (fun γ g hγ => hcg _ _ (inv_S M (uni_map (algebraMap k (Ad k)) ((Qs_zero_iff_unipotent γ).1 hγ)) g)) fun y hy => ?_)
    rw [Set.indicator_of_mem (V_sub M (near_V C (by norm_num) hy))]; exact le_rfl
  · rw [hint]
    have hsub : (UnipotentSaturatedNeighbourhood M : Set (G k m)) ⊆ {g | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ (2 * ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ + 1 / 2)} :=
      fun g ⟨y, hy, h⟩ => ⟨y, hy, levelIdentityNeighbourhood_subset_Om C M h⟩
    exact lt_of_le_of_lt (measure_mono hsub) ((hmod k m).2 _).2
  · have h2 : (jE (1 : GL (Fin m) (EE k)) : G k m) ∈ UnipotentSaturatedNeighbourhood M := by rw [map_one]; exact h1
    filter_upwards [C.cont.2.1.continuousAt.preimage_mem_nhds ((open_S C M).mem_nhds h2)] with x hx
    exact (hF _).2 hx
  · have := hμ
    obtain ⟨R, hR⟩ := exists_torus_entries_bound hiw hS C A M
    exact lintegral_mul_prod_density_lt_top μ ν hν (fun p => (UnipotentSaturatedNeighbourhood M).indicator (1 : G k m → ℝ≥0∞) (jE (gQ A fun i => tk (p i)))) R
      (fun p => by rw [Set.indicator_apply]; split_ifs <;> simp) (fun p a1 a2 a3 => hR p a1 a2 ((hF _).1 a3))

end GeneralLinearForms.Proofs₂.InvariantMeasureTestFunction
