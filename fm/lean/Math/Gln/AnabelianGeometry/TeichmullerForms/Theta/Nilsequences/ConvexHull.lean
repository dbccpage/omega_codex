import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {Γ Γ' X : Type*} {F : Γ → ℂ}

theorem subset_hull (K : Set (Γ → ℂ)) : K ⊆ closure (convexHull ℝ K) :=
  (subset_convexHull ℝ K).trans subset_closure

theorem convex_hull (K : Set (Γ → ℂ)) : Convex ℝ (closure (convexHull ℝ K)) := (convex_convexHull ℝ K).closure

theorem hull_subset {K s : Set (Γ → ℂ)} (h : K ⊆ s) (hs : Convex ℝ s) (hc : IsClosed s) :
    closure (convexHull ℝ K) ⊆ s :=
  closure_minimal (convexHull_min h hs) hc

theorem map_mem_hull {K : Set (Γ → ℂ)} {K' : Set (Γ' → ℂ)} (hF : F ∈ closure (convexHull ℝ K))
    (L : Γ' → ℂ →L[ℝ] ℂ) (i : Γ' → Γ) (h : ∀ G ∈ K, (fun y => L y (G (i y))) ∈ closure (convexHull ℝ K')) :
    (fun y => L y (F (i y))) ∈ closure (convexHull ℝ K') :=
  let T : (Γ → ℂ) →L[ℝ] Γ' → ℂ := .pi fun y => (L y).comp (.proj (i y))
  hull_subset (s := T ⁻¹' closure (convexHull ℝ K')) h ((convex_hull K').linear_preimage T.toLinearMap)
    (isClosed_closure.preimage T.continuous) hF

theorem norm_le_of_mem_hull {K : Set (Γ → ℂ)} (hF : F ∈ closure (convexHull ℝ K)) {y : Γ} {C : ℝ}
    (h : ∀ G ∈ K, ‖G y‖ ≤ C) : ‖F y‖ ≤ C :=
  mem_closedBall_zero_iff.1 <| hull_subset (s := (fun G => G y) ⁻¹' Metric.closedBall 0 C)
    (fun G hG => mem_closedBall_zero_iff.2 (h G hG))
    ((convex_closedBall 0 C).linear_preimage (LinearMap.proj (φ := fun _ : Γ => ℂ) y))
    (Metric.isClosed_closedBall.preimage (continuous_apply y)) hF

theorem isCompact_hull {K : Set (Γ → ℂ)} (h : IsCompact K) : IsCompact (closure (convexHull ℝ K)) := by
  choose C hC using fun y => h.exists_bound_of_continuousOn (continuous_apply y).continuousOn
  exact (isCompact_univ_pi fun y => isCompact_closedBall (0 : ℂ) (C y)).of_isClosed_subset isClosed_closure
    fun F hF y _ => mem_closedBall_zero_iff.2 (norm_le_of_mem_hull hF (hC y))

theorem exists_integral_of_mem_hull {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {g : K → Γ → ℂ} (hg : Continuous g)
    (h : F ∈ closure (convexHull ℝ (Set.range g))) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧ F = fun y => ∫ k, g k y ∂ν := by
  let b (y : Γ) := BoundedContinuousFunction.mkOfCompact ⟨(g · y), (continuous_apply y).comp hg⟩
  let T (ν : ProbabilityMeasure K) (y : Γ) : ℂ := ∫ k, b y k ∂ν
  have hT : Continuous T := continuous_pi fun y => continuous_iff_continuousAt.2 fun ν =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 tendsto_id (b y)
  suffices F ∈ Set.range T from let ⟨ν, hν⟩ := this; ⟨ν, ν.2, hν.symm⟩
  refine hull_subset ?_ ?_ (isCompact_range hT).isClosed h
  · rintro _ ⟨k, rfl⟩
    exact ⟨⟨.dirac k, inferInstance⟩, funext fun y => integral_dirac _ k⟩
  · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ s t hs ht hst
    lift s to NNReal using hs
    lift t to NNReal using ht
    refine ⟨⟨s • μ.toMeasure + t • ν.toMeasure, ⟨?_⟩⟩, funext fun y => ?_⟩
    · have : s + t = 1 := by exact_mod_cast hst
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ, ← add_smul, this,
        one_smul]
    · refine (integral_add_measure ((b y).integrable _) ((b y).integrable _)).trans ?_
      rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure]
      rfl

theorem exists_separating_sum {s : Set (Γ → ℂ)} (hs : Convex ℝ s) (hc : IsClosed s) (hF : F ∉ s) :
    ∃ (I : Finset Γ) (c : Γ → ℂ) (u : ℝ), (∀ G ∈ s, (∑ y ∈ I, c y * G y).re < u) ∧ u < (∑ y ∈ I, c y * F y).re := by
  classical
  obtain ⟨I, t, ht, hI⟩ := isOpen_pi_iff.1 hc.isOpen_compl F hF
  let R := LinearMap.funLeft ℝ ℂ ((↑) : I → Γ)
  have : R F ∉ closure (R '' s) := fun h => by
    obtain ⟨_, h₁, G, hG, rfl⟩ := mem_closure_iff.1 h (Set.univ.pi fun i : I => t i)
      (isOpen_set_pi Set.finite_univ fun i _ => (ht i i.2).1) fun i _ => (ht i i.2).2
    exact hI (fun i hi => h₁ ⟨i, hi⟩ trivial) hG
  obtain ⟨f, u, h₁, h₂⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) (hs.linear_image R).closure isClosed_closure this
  have key (G : Γ → ℂ) : ∑ y ∈ I, f (fun i => if y = i then 1 else 0) * G y = f (R G) := by
    rw [← Finset.sum_coe_sort]
    refine Eq.trans ?_ (f.toLinearMap.pi_apply_eq_sum_univ (R G)).symm
    simp [R, mul_comm]
  exact ⟨I, fun y => f fun i => if y = i then 1 else 0, u,
    fun G hG => by rw [key]; exact h₁ _ (subset_closure ⟨G, hG, rfl⟩), by rw [key]; exact h₂⟩

theorem integral_mem_of_convex [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {s : Set (Γ → ℂ)}
    (hs : Convex ℝ s) (hc : IsClosed s) {G : X → Γ → ℂ} (hi : ∀ y, Integrable (G · y) μ)
    (h : ∀ᵐ x ∂μ, G x ∈ s) : (fun y => ∫ x, G x y ∂μ) ∈ s := by
  by_contra hn
  obtain ⟨I, c, u, h₁, h₂⟩ := exists_separating_sum hs hc hn
  have hi' : ∀ y ∈ I, Integrable (fun x => c y * G x y) μ := fun y _ => (hi y).const_mul _
  have := (convex_halfSpace_re_le u).integral_mem (isClosed_le Complex.continuous_re continuous_const)
    (h.mono fun x hx => (h₁ _ hx).le) (integrable_finsetSum I hi')
  simp only [integral_finsetSum I hi', integral_const_mul] at this
  exact h₂.not_ge this

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
