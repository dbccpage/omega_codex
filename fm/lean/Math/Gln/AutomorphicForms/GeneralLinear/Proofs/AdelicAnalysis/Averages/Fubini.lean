import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Averages.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicAverages
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem isFiniteMeasure_restrict_fundamentalDomain_pi [(muA k).IsAddHaarMeasure] (h1 : muA k (D0 k) = 1) (ι : Type) [Fintype ι] :
    IsFiniteMeasure ((muP k ι).restrict (DD k ι)) :=
  ⟨by rw [Measure.restrict_apply_univ, measure_fundamentalDomain_pi_eq_one h1]; simp⟩

theorem continuous_average_parameter [(muA k).IsAddHaarMeasure] (h1 : muA k (D0 k) = 1) (hm : MeasurableSet (D0 k))
    (hb : ∃ R, D0 k ⊆ box R) (hc : ∀ R : ℝ, IsCompact (box (k := k) R)) {ι : Type} [Fintype ι]
    (X : Type) [TopologicalSpace X] [FirstCountableTopology X] (F : X → (ι → Ad k) → ℂ) (hF : Continuous F.uncurry) :
    Continuous fun a => avg (F a) := by
  have := isFiniteMeasure_restrict_fundamentalDomain_pi h1 ι
  obtain ⟨K, hK, hDK⟩ := isCompact_of_domain_subset_box (ι := ι) hb hc
  rw [continuous_iff_continuousAt]; intro a0
  have hc0 : ∀ a, Continuous (F a) := fun a => hF.comp (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc0 a0).continuousOn
  have hev : ∀ᶠ a in 𝓝 a0, ∀ y ∈ K, ‖F a y‖ < M + 1 := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have h : ContinuousAt (fun z : X × (ι → Ad k) => ‖F z.1 z.2‖) (a0, y) := hF.norm.continuousAt
    exact h.eventually (gt_mem_nhds (by linarith [hM y hy]))
  unfold avg
  apply continuousAt_of_dominated (bound := fun _ => M + 1)
  · exact Eventually.of_forall fun a => (hc0 a).aestronglyMeasurable
  · filter_upwards [hev] with a ha
    exact (ae_restrict_iff' (mDD hm)).2 (Eventually.of_forall fun y hy => (ha y (hDK hy)).le)
  · exact integrable_const _
  · exact Eventually.of_forall fun y => (hF.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt

theorem average_average_swap [(muA k).IsAddHaarMeasure]
    (hb : ∃ R, D0 k ⊆ box R) (hc : ∀ R : ℝ, IsCompact (box (k := k) R)) {ι : Type} [Fintype ι]
    (κ : Type) [Fintype κ] (F : (ι → Ad k) → (κ → Ad k) → ℂ) (hF : Continuous F.uncurry) :
    avg (fun x => avg (F x)) = avg fun y => avg fun x => F x y := by
  have : (muP k ι).IsAddHaarMeasure := by unfold muP; infer_instance
  have : (muP k κ).IsAddHaarMeasure := by unfold muP; infer_instance
  obtain ⟨K1, hK1, h1'⟩ := isCompact_of_domain_subset_box (ι := ι) hb hc
  obtain ⟨K2, hK2, h2'⟩ := isCompact_of_domain_subset_box (ι := κ) hb hc
  have hi : Integrable (Function.uncurry F) (((muP k ι).restrict (DD k ι)).prod ((muP k κ).restrict (DD k κ))) := by
    rw [Measure.prod_restrict]
    exact iOn hF (hK1.prod hK2) (Set.prod_mono h1' h2')
  exact integral_integral_swap hi

end GeneralLinearForms.Proofs₂.AdelicAverages
