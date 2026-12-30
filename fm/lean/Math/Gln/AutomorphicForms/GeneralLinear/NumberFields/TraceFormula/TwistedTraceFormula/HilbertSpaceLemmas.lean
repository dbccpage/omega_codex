import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.SpectralSide

open MeasureTheory Topology Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Classical

noncomputable section
namespace GeneralLinearForms.TwistedTrace
variable {V X Z H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [MeasurableSpace X] [MeasurableSpace Z]

theorem parseval {I : Type} [Countable I] (e : HilbertBasis I ℂ V) (μ : Measure X) [IsFiniteMeasure μ] {a b : X → V} {C C' : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (ba : ∀ x, ‖a x‖ ≤ C) (bb : ∀ x, ‖b x‖ ≤ C') :
    HasSum (fun i => ∫ x, ⟪a x, e i⟫_ℂ * ⟪e i, b x⟫_ℂ ∂μ) (∫ x, ⟪a x, b x⟫_ℂ ∂μ) := by
  have s : ∀ v : V, HasSum (fun i => ‖⟪e i, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := fun v => by
    convert Complex.hasSum_re (e.hasSum_inner_mul_inner v v) using 1
    · ext i
      rw [← inner_conj_symm v, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
  refine hasSum_integral_of_dominated_convergence (fun i x => ‖⟪e i, a x⟫_ℂ‖ ^ 2 + ‖⟪e i, b x⟫_ℂ‖ ^ 2)
    (fun i => (ha.inner aestronglyMeasurable_const).mul (aestronglyMeasurable_const.inner hb)) (fun i => .of_forall fun x => ?_)
    (.of_forall fun x => ((s _).add (s _)).summable) ?_ (.of_forall fun x => e.hasSum_inner_mul_inner _ _)
  · rw [norm_mul, norm_inner_symm (a x)]
    nlinarith [sq_nonneg (‖⟪e i, a x⟫_ℂ‖ - ‖⟪e i, b x⟫_ℂ‖), mul_nonneg (norm_nonneg ⟪e i, a x⟫_ℂ) (norm_nonneg ⟪e i, b x⟫_ℂ)]
  · simp only [((s _).add (s _)).tsum_eq]
    refine .of_bound ((ha.norm.pow 2).add (hb.norm.pow 2)) (C ^ 2 + C' ^ 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exacts [ba x, bb x]

theorem round [TopologicalSpace.SeparableSpace V] (μ : Measure X) [IsFiniteMeasure μ] {a b : X → V} {C C' : ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (ba : ∀ x, ‖a x‖ ≤ C) (bb : ∀ x, ‖b x‖ ≤ C') (E T : V →L[ℂ] V)
    (sa : ∀ v w, ⟪v, E w⟫_ℂ = ⟪E v, w⟫_ℂ) (h : ∀ u v, ∫ x, ⟪a x, v⟫_ℂ * ⟪E u, b x⟫_ℂ ∂μ = ∫ x, ⟪a x, E v⟫_ℂ * ⟪u, b x⟫_ℂ ∂μ) :
    ∫ x, ⟪a x, (T * E) (b x)⟫_ℂ ∂μ = ∫ x, ⟪a x, (E * T) (b x)⟫_ℂ ∂μ := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ V
  have : Countable w := by
    refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (e i) (1 / 2)) (fun i k hik => Metric.ball_disjoint_ball ?_)
      (fun _ => Metric.isOpen_ball) fun _ => Metric.nonempty_ball.2 (by norm_num)
    have := norm_inner_le_norm (𝕜 := ℂ) (e i) (e i - e k)
    rw [inner_sub_right, e.orthonormal.2 hik, inner_self_eq_norm_sq_to_K, e.orthonormal.1] at this
    simpa [dist_eq_norm, ← two_mul] using this
  have h1 := parseval e μ ha ((T * E).continuous.comp_aestronglyMeasurable hb) ba fun x => (T * E).le_opNorm_of_le (bb x)
  have h2 := parseval e μ (E.continuous.comp_aestronglyMeasurable ha) (T.continuous.comp_aestronglyMeasurable hb)
    (fun x => E.le_opNorm_of_le (ba x)) fun x => T.le_opNorm_of_le (bb x)
  simp only [← sa] at h2
  refine h1.unique ?_
  convert h2 using 2 with i
  · simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left T, sa (T.adjoint _), h]
  · rfl

theorem intertwine [Group H] {σ σ' : H →* (V →L[ℂ] V)} (hσ : ∀ y, star (σ y) = σ y⁻¹) (hσ' : ∀ y, star (σ' y) = σ' y⁻¹) {𝔅 : Set (H →₀ ℂ)}
    {E E' : V →L[ℂ] V} (p : IsStarProjection E) (p' : IsStarProjection E') (e : ∀ w, E w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • σ y w) = 0)
    (e' : ∀ w, E' w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • σ' y w) = 0) (S : V →L[ℂ] V) (c : H ≃* H)
    (hc : ∀ B ∈ 𝔅, B.equivMapDomain c.toEquiv ∈ 𝔅 ∧ B.equivMapDomain c.symm.toEquiv ∈ 𝔅) (hS : ∀ y, σ' y * S = S * σ (c y)) : S * E = E' * S := by
  have key : ∀ {σ σ' : H →* (V →L[ℂ] V)} {E E' : V →L[ℂ] V}, IsStarProjection E → (∀ w, E w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • σ y w) = 0) →
      (∀ w, E' w = w ↔ ∀ B ∈ 𝔅, (B.sum fun y c => c • σ' y w) = 0) → ∀ (S : V →L[ℂ] V) (c : H ≃ H), (∀ B ∈ 𝔅, B.equivMapDomain c ∈ 𝔅) →
      (∀ y, σ' y * S = S * σ (c y)) → E' * (S * E) = S * E := by
    intro σ σ' E E' p e e' S c hc hS
    ext1 v
    refine (e' _).2 fun B hB => ?_
    have := congrArg S ((e (E v)).1 (DFunLike.congr_fun p.isIdempotentElem.eq v) _ (hc B hB))
    rw [Finsupp.sum_equivMapDomain, map_zero, Finsupp.sum, map_sum] at this
    refine (Finset.sum_congr rfl fun y _ => ?_).trans this
    rw [map_smul]
    exact congrArg _ (DFunLike.congr_fun (hS y) (E v))
  have h1 := key p e e' S c.toEquiv (fun B hB => (hc B hB).1) hS
  have h2 := congrArg star (key p' e' e (star S) c.symm.toEquiv (fun B hB => (hc B hB).2) fun y => by
    have := congrArg star (hS (c.symm y)⁻¹)
    simpa [hσ, hσ'] using this.symm)
  simp only [star_mul, star_star, p.isSelfAdjoint.star_eq, p'.isSelfAdjoint.star_eq, mul_assoc] at h2
  exact h1.symm.trans h2

theorem fubini_L2 {μ : Measure X} {ν : Measure Z} [SFinite μ] [SFinite ν] (a b : Z → Lp ℂ 2 μ) {w : Z → ℂ} {φ : X → Z → ℂ} {C C' : ℝ}
    (hφ : Measurable φ.uncurry) (hw : Integrable w ν) (ba : ∀ z, ‖a z‖ ≤ C) (bb : ∀ z, ‖b z‖ ≤ C')
    (e : ∀ z, ∀ᵐ x ∂μ, φ x z = w z * ⟪a z x, b z x⟫_ℂ) :
    Integrable (fun x => ∫ z, φ x z ∂ν) μ ∧ ∫ x, ∫ z, φ x z ∂ν ∂μ = ∫ z, w z * ⟪a z, b z⟫_ℂ ∂ν := by
  have s : ∀ u : Lp ℂ 2 μ, Integrable (fun x => ‖u x‖ ^ 2) μ ∧ ∫ x, ‖u x‖ ^ 2 ∂μ = ‖u‖ ^ 2 := fun u => by
    have := L2.integrable_inner (𝕜 := ℂ) u u
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u, L2.inner_def, ← integral_re this]
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ⟨this.re, trivial⟩
  have m := hφ.aestronglyMeasurable (μ := μ.prod ν)
  suffices i : Integrable φ.uncurry (μ.prod ν) from ⟨i.integral_prod_left, (integral_integral_swap i).trans
    (by simp only [L2.inner_def, ← integral_const_mul, integral_congr_ae (e _)])⟩
  refine (integrable_prod_iff' m).2 ⟨.of_forall fun z => ?_, ?_⟩
  · exact ((L2.integrable_inner (a z) (b z)).const_mul (w z)).congr ((e z).mono fun x hx => hx.symm)
  · refine (hw.norm.mul_const (C ^ 2 + C' ^ 2)).mono' m.norm.prod_swap.integral_prod_right' (.of_forall fun z => ?_)
    refine (norm_integral_le_of_norm_le (((s (a z)).1.add (s (b z)).1).const_mul ‖w z‖) ((e z).mono fun x hx => ?_)).trans ?_
    · simp only [norm_norm, Function.uncurry, hx, norm_mul, Pi.add_apply]
      gcongr
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [sq_nonneg (‖a z x‖ - ‖b z x‖), mul_nonneg (norm_nonneg (a z x)) (norm_nonneg (b z x))]
    · simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add (s _).1 (s _).1, (s _).2, (s _).2]
      gcongr
      exacts [ba z, bb z]

end GeneralLinearForms.TwistedTrace
