import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open MeasureTheory BoundedContinuousFunction Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

lemma nsq {𝕜 : Type} [RCLike 𝕜] (f : X →ᵇ 𝕜) : ‖toLp 2 μ 𝕜 f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := BoundedContinuousFunction.inner_toLp μ f f
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∀ x, f x * conj (f x) = ((‖f x‖ ^ 2 : ℝ) : 𝕜) := fun x => by
    rw [RCLike.mul_conj]; push_cast; rfl
  simp only [h2] at h
  rw [integral_ofReal] at h
  exact_mod_cast h

lemma l1 (f : X →ᵇ ℂ) :
    ∫ x, ‖f x‖ ∂μ ≤ ‖toLp 2 μ ℝ (const X (1 : ℝ))‖ * ‖toLp 2 μ ℂ f‖ := by
  have h := BoundedContinuousFunction.inner_toLp μ (const X (1 : ℝ)) f.normComp
  have h1 : ‖toLp 2 μ ℝ f.normComp‖ = ‖toLp 2 μ ℂ f‖ := by
    have a := nsq μ f.normComp
    have b := nsq μ f
    simp only [coe_normComp, Function.comp_apply, norm_norm] at a
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (a.trans b.symm)
  have h2 := real_inner_le_norm (toLp 2 μ ℝ (const X (1 : ℝ))) (toLp 2 μ ℝ f.normComp)
  rw [h, h1] at h2
  simpa using h2

lemma dc (ψ : ℕ → X →ᵇ ℂ) (ψ' : X →ᵇ ℂ) (B : ℝ) (hB : ∀ n, ‖ψ n‖ ≤ B)
    (hp : ∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 (ψ' x))) :
    Tendsto (fun n => toLp 2 μ ℂ (ψ n)) atTop (𝓝 (toLp 2 μ ℂ ψ')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => ∫ x, ‖(ψ n - ψ') x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B + ‖ψ'‖) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · exact ((ψ n - ψ').continuous.norm.pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc ‖(ψ n - ψ') x‖ ≤ ‖ψ n - ψ'‖ := norm_coe_le_norm _ x
        _ ≤ ‖ψ n‖ + ‖ψ'‖ := norm_sub_le _ _
        _ ≤ B + ‖ψ'‖ := by linarith [hB n]
    · refine Eventually.of_forall fun x => ?_
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (hp x)).pow 2
      simpa using h2
  have h3 : Tendsto (fun n => √(∫ x, ‖(ψ n - ψ') x‖ ^ 2 ∂μ)) atTop (𝓝 √(∫ _, (0 : ℝ) ∂μ)) :=
    (Real.continuous_sqrt.tendsto _).comp h1
  simp only [integral_zero, Real.sqrt_zero] at h3
  refine h3.congr fun n => ?_
  rw [← nsq, Real.sqrt_sq (norm_nonneg _), map_sub]

theorem cpt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (B : H →L[ℂ] (X →ᵇ ℂ)) :
    IsCompactOperator (toLp 2 μ ℂ ∘L B) := by
  refine ⟨(toLp 2 μ ℂ ∘L B) '' Metric.closedBall 0 1, IsSeqCompact.isCompact ?_,
    mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) (Set.subset_preimage_image _ _)⟩
  intro y hy
  choose h hh hy using hy
  have hsc := WeakDual.isSeqCompact_closedBall ℂ H (0 : StrongDual ℂ H) 1
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hsc (x := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (h n)))
    (fun n => by
      have := hh n
      simpa using this)
  obtain ⟨h', hh'⟩ : ∃ h' : H, InnerProductSpace.toDual ℂ H h' = WeakDual.toStrongDual a :=
    ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual a), by simp⟩
  have hn : ‖h'‖ ≤ 1 := by
    have : ‖WeakDual.toStrongDual a‖ ≤ 1 := by simpa using ha
    rwa [← hh', LinearIsometryEquiv.norm_map] at this
  have hw : ∀ g : H, Tendsto (fun n => ⟪h (φ n), g⟫_ℂ) atTop (𝓝 ⟪h', g⟫_ℂ) := fun g => by
    have h1 := ((WeakDual.eval_continuous g).tendsto a).comp hlim
    have h2 : a g = ⟪h', g⟫_ℂ := by
      have := congrArg (fun l : StrongDual ℂ H => l g) hh'
      simpa using this.symm
    rw [h2] at h1
    exact h1
  refine ⟨_, ⟨h', by simpa using hn, rfl⟩, φ, hφ, ?_⟩
  have hy' : y ∘ φ = fun n => toLp 2 μ ℂ (B (h (φ n))) := funext fun n => (hy (φ n)).symm
  rw [hy']
  refine dc μ _ _ (‖B‖ * 1) (fun n => ?_) (fun x => ?_)
  · refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa using hh (φ n)
  · obtain ⟨k, hk⟩ : ∃ k : H, ∀ u, ⟪k, u⟫_ℂ = B u x :=
      ⟨(InnerProductSpace.toDual ℂ H).symm ((evalCLM ℂ x).comp B), fun u => by simp⟩
    have h1 := (Complex.continuous_conj.tendsto _).comp (hw k)
    simpa [Function.comp_def, inner_conj_symm, hk] using h1

end GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness
