import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds

open Filter Complex MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PointOffHyperplanes
open GeneralLinearForms.ConverseTheoremPreliminaries

theorem exists_gen {ι V : Type} [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (l : ι → V →ₗ[ℝ] ℝ) (l₀ : V →ₗ[ℝ] ℝ) : ∃ x₀ : V, ∀ i, l i x₀ = l₀ x₀ → l i = l₀ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hset : ∀ i, l i ≠ l₀ → {x : V | l i x = l₀ x → l i = l₀} = (LinearMap.ker (l i - l₀) : Set V)ᶜ := by
    intro i h
    ext x
    simp [h, sub_eq_zero]
  have hD : Dense (⋂ i, {x : V | l i x = l₀ x → l i = l₀}) := by
    apply dense_iInter_of_isOpen
    · intro i
      by_cases h : l i = l₀
      · simp [h]
      · rw [hset i h]
        exact (isClosed_singleton.preimage (LinearMap.continuous_of_finiteDimensional (l i - l₀))).isOpen_compl
    · intro i
      by_cases h : l i = l₀
      · simp [h]
      · rw [hset i h, ← interior_eq_empty_iff_dense_compl]
        by_contra hne
        apply h
        have := Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.2 hne)
        rw [LinearMap.ker_eq_top, sub_eq_zero] at this
        exact this
  obtain ⟨x₀, hx⟩ := hD.nonempty
  exact ⟨x₀, fun i => Set.mem_iInter.1 hx i⟩

theorem int_count {ι : Type} [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Countable ι] (f : ι → ℂ)
    (hf : Summable fun i => ‖f i‖) : ∫ i, f i ∂Measure.count = ∑' i, f i := by
  rw [integral_countable (integrable_count_iff.2 hf)]
  simp

theorem main : FourierLaplaceUniqueness → St_ap := by
  intro hfu ι V _ _ _ _ c l l₀ hc h0
  obtain ⟨x₀, hx₀⟩ := exists_gen l l₀
  letI : MeasurableSpace ι := ⊤
  haveI : DiscreteMeasurableSpace ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hcn : Summable fun i => ‖c i‖ := summable_norm_iff.2 hc
  have hphase : ∀ (t : ℝ) (i : ι), ((((0 : ℝ) : ℂ) + (t : ℂ) * I) * ((l i x₀ : ℝ) : ℂ)) = ((l i (t • x₀) : ℝ) : ℂ) * I := by
    intro t i
    rw [map_smul, smul_eq_mul]
    push_cast
    ring
  have key := hfu ι Measure.count (fun i => l i x₀) c 0 (l₀ x₀) (l₀ x₀) Measurable.of_discrete
    (by
      refine integrable_count_iff.2 ?_
      simpa using hcn)
    (by
      intro t
      have e1 : ∀ i, c i * exp ((((0 : ℝ) : ℂ) + (t : ℂ) * I) * ((l i x₀ : ℝ) : ℂ)) = c i * exp (((l i (t • x₀) : ℝ) : ℂ) * I) := by
        intro i; rw [hphase]
      simp only [e1]
      rw [int_count]
      · exact h0 (t • x₀)
      · refine hcn.congr fun i => ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [← integral_indicator MeasurableSet.of_discrete, int_count] at key
  · refine (tsum_congr fun i => ?_).trans key
    have hiff : (l i x₀ ∈ Set.Icc (l₀ x₀) (l₀ x₀)) ↔ l i = l₀ := by
      rw [Set.Icc_self, Set.mem_singleton_iff]
      exact ⟨hx₀ i, fun h => by rw [h]⟩
    by_cases h : l i = l₀
    · rw [if_pos h, Set.indicator_of_mem (show i ∈ {x | l x x₀ ∈ Set.Icc (l₀ x₀) (l₀ x₀)} from hiff.2 h)]
    · rw [if_neg h, Set.indicator_of_notMem (show i ∉ {x | l x x₀ ∈ Set.Icc (l₀ x₀) (l₀ x₀)} from fun h' => h (hiff.1 h'))]
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hcn
    exact norm_indicator_le_norm_self c i

end GeneralLinearForms.Proofs₂.PointOffHyperplanes
