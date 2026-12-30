import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.ConvexHull
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter MeasureTheory Metric Set Siegel Topology
open scoped Pointwise

theorem exists_probabilityMeasure {X U : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] (g : U → C(X, ℂ)) {F : U → ℂ}
    (hg : ∀ x (a : ℂ), ‖a‖ = 1 → ∃ x', ∀ y, g y x' = a * g y x)
    (hF : ∀ (s : Finset U) (c : U → ℂ), (∀ x, ‖∑ y ∈ s, c y * g y x‖ ≤ 1) → ‖∑ y ∈ s, c y * F y‖ ≤ 1) :
    ∃ μ : ProbabilityMeasure X, (fun y => ∫ x, g y x ∂μ) = F := by
  suffices h : F ∈ closure (convexHull ℝ (range fun x y => g y x)) from
    let ⟨μ, hμ, e⟩ := Nil.exists_integral_of_mem_hull (continuous_pi fun y => (g y).2) h
    ⟨⟨μ, hμ⟩, e.symm⟩
  by_contra hn
  obtain ⟨s, c, u, hL, hu⟩ := Nil.exists_separating_sum (Nil.convex_hull _) isClosed_closure hn
  have key (x) : ‖∑ y ∈ s, c y * g y x‖ < u := by
    obtain ⟨a, ha, h⟩ := Complex.exists_norm_eq_mul_self (∑ y ∈ s, c y * g y x)
    obtain ⟨x', hx⟩ := hg x a ha
    simpa only [hx, mul_left_comm _ a, ← Finset.mul_sum, ← h, Complex.ofReal_re] using
      hL _ (Nil.subset_hull _ ⟨x', rfl⟩)
  have h0 : 0 < u := (norm_nonneg _).trans_lt (key (Classical.arbitrary X))
  have := hF s (c · / u)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, norm_div, Complex.norm_of_nonneg h0.le, div_le_one h0] at this
  exact (hu.trans_le (Complex.re_le_norm _)).not_ge (this fun x => (key x).le)

section dominated
variable {V : Type} {n : ℕ} {K : Set (V → ℂ)} {C : ℝ} {F : (Fin n → V) → ℂ}

theorem tensorPower_smul {R : Type*} [CommMonoid R] (a : R) (ϑ : V → R) (y : Fin n → V) :
    tensorPower n (a • ϑ) y = a ^ n * tensorPower n ϑ y := by
  simp [tensorPower, Finset.prod_mul_distrib]

theorem tensorPower_append {R : Type*} [CommMonoid R] {m : ℕ} (ϑ : V → R) (x : Fin m → V) (y : Fin n → V) :
    tensorPower (m + n) ϑ (Fin.append x y) = tensorPower m ϑ x * tensorPower n ϑ y := by
  simp [tensorPower, Fin.prod_univ_add]

def IsDominated (K : Set (V → ℂ)) (C : ℝ) (F : (Fin n → V) → ℂ) : Prop :=
  ∀ (s : Finset (Fin n → V)) (c : (Fin n → V) → ℂ),
    (∀ ϑ ∈ K, ‖∑ y ∈ s, c y * tensorPower n ϑ y‖ ≤ 1) → ‖∑ y ∈ s, c y * F y‖ ≤ C

theorem IsDominated.const_mul (h : IsDominated K C F) (a : ℂ) :
    IsDominated K (‖a‖ * C) fun y => a * F y := fun s c hc => by
  simp_rw [mul_left_comm _ a, ← Finset.mul_sum, norm_mul]
  exact mul_le_mul_of_nonneg_left (h s c hc) (norm_nonneg _)

theorem IsDominated.exists_measure (h : IsDominated K C F) (hK : IsCompact K) (hn : 0 < n) :
    ∃ μ : Measure ↥(sphere (0 : ℂ) 1 • K), IsFiniteMeasure μ ∧ ∀ y, F y = ∫ ϑ, tensorPower n ϑ.1 y ∂μ := by
  have hC : 0 < C + 1 := by linarith [show 0 ≤ C by simpa using h ∅ 0]
  obtain rfl | ⟨ϑ₀, h₀⟩ := K.eq_empty_or_nonempty
  · refine ⟨0, inferInstance, fun y => ?_⟩
    by_contra hy
    have := h {y} (fun _ => (C + 1 : ℝ) / F y) (by simp)
    rw [Finset.sum_singleton, div_mul_cancel₀ _ (by simpa using hy), Complex.norm_of_nonneg hC.le] at this
    linarith
  have hsub : K ⊆ sphere (0 : ℂ) 1 • K := fun ϑ h => ⟨1, by simp, ϑ, h, one_smul _ _⟩
  let X := ↥(sphere (0 : ℂ) 1 • K)
  have : CompactSpace X := isCompact_iff_compactSpace.1 ((isCompact_sphere _ _).smul_set hK)
  have : Nonempty X := ⟨⟨ϑ₀, hsub h₀⟩⟩
  have hc (v) : Continuous fun ϑ : X => ϑ.1 v := (continuous_apply v).comp continuous_subtype_val
  have hm (y) : Measurable fun ϑ : X => tensorPower n ϑ.1 y :=
    Finset.measurable_prod _ fun i _ => measurable_subtype_coe.eval
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hle : Subtype.instMeasurableSpace ≤ borel X :=
    (measurable_pi_iff.2 fun v => (hc v).measurable : Measurable fun ϑ : X => ϑ.1).comap_le
  obtain ⟨μ, hμ⟩ := exists_probabilityMeasure (X := X) (F := fun y => ((C + 1)⁻¹ : ℝ) * F y)
    (fun y => ⟨fun ϑ => tensorPower n ϑ.1 y, continuous_finsetProd _ fun i _ => hc _⟩) (by
      rintro ⟨_, b, hb, ϑ, hϑ, rfl⟩ a ha
      obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hn
      rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at ha
      exact ⟨⟨_, a * b, by simpa [ha] using hb, ϑ, hϑ, mul_smul _ _ _⟩, tensorPower_smul _ _⟩)
    fun s c hc => (h.const_mul _ s c fun ϑ hϑ => hc ⟨ϑ, hsub hϑ⟩).trans (by
      rw [Complex.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hC]
      linarith)
  refine ⟨((C + 1).toNNReal • (μ : Measure X)).trim hle, inferInstance, fun y => ?_⟩
  rw [← integral_trim hle (hm y).stronglyMeasurable, integral_smul_nnreal_measure,
    show ∫ ϑ : X, tensorPower n ϑ.1 y ∂μ = _ from congrFun hμ y, NNReal.smul_def, Real.coe_toNNReal _ hC.le,
    ← Complex.real_smul, smul_inv_smul₀ hC.ne']

end dominated

variable {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] {δ : ℚ_[p]} {K K' : Set ((d → ℚ_[p]) → ℂ)} {n c : ℕ}

theorem isHalfFamily_circled (h : IsHalfFamily δ K) : IsHalfFamily δ (sphere (0 : ℂ) 1 • K) := by
  obtain ⟨C, hC, hc, B, h⟩ := h
  refine ⟨C, hC, hc, B, ?_⟩
  rintro _ ⟨a, ha, ϑ, hϑ, rfl⟩
  obtain ⟨τ, hτ, ι, κ, hι, hκ, e⟩ := h ϑ hϑ
  exact ⟨τ, hτ, ι, a * κ, hι, by simpa [mem_sphere_zero_iff_norm.1 ha], by simp [e, mul_assoc]⟩

theorem isHalfFamily_union (h : IsHalfFamily δ K) (h' : IsHalfFamily δ K') : IsHalfFamily δ (K ∪ K') := by
  obtain ⟨C, hC, hc, B, h⟩ := h
  obtain ⟨C', hC', hc', B', h'⟩ := h'
  refine ⟨C ∪ C', union_subset hC hC', hc.union hc', max B B', ?_⟩
  rintro ϑ (hϑ | hϑ)
  · obtain ⟨τ, hτ, ι, κ, hι, hκ, e⟩ := h ϑ hϑ
    exact ⟨τ, .inl hτ, ι, κ, hι, le_max_of_le_left hκ, e⟩
  · obtain ⟨τ, hτ, ι, κ, hι, hκ, e⟩ := h' ϑ hϑ
    exact ⟨τ, .inr hτ, ι, κ, hι, le_max_of_le_right hκ, e⟩

theorem IsDominated.isThetaIntegral [DecidableEq d] {C : ℝ} {F : (Fin n → d → ℚ_[p]) → ℂ}
    (h : IsDominated K C F) (hn : 0 < n) (hc : IsCompact K) (hK : IsHalfFamily δ K)
    (hh : ∀ ϑ ∈ K, IsHomogeneous δ c ϑ) : IsThetaIntegral δ c F := by
  refine ⟨_, (isCompact_sphere _ _).smul_set hc, isHalfFamily_circled hK, ?_, h.exists_measure hc hn⟩
  rintro _ ⟨a, -, ϑ, hϑ, rfl⟩
  obtain ⟨h0, h1, h2⟩ := hh ϑ hϑ
  exact ⟨h0, fun b hb => (h1 b hb).smul a, fun y => by
    simp only [Pi.smul_apply, ← Finset.smul_sum, h2, smul_comm a]⟩

variable (d δ n) in
def powerMixtures : Submodule ℂ ((Fin n → d → ℚ_[p]) → ℂ) where
  carrier := {F | ∃ K C, IsCompact K ∧ IsHalfFamily δ K ∧ IsDominated K C F}
  zero_mem' := ⟨∅, 0, isCompact_empty, ⟨∅, by simp⟩, by simp [IsDominated]⟩
  smul_mem' := fun a _ ⟨K, _, hc, hK, h⟩ => ⟨K, _, hc, hK, h.const_mul a⟩
  add_mem' := by
    rintro F F' ⟨K, C, hc, hK, h⟩ ⟨K', C', hc', hK', h'⟩
    refine ⟨K ∪ K', C + C', hc.union hc', isHalfFamily_union hK hK', fun s c H => ?_⟩
    simpa [mul_add, Finset.sum_add_distrib] using
      norm_add_le_of_le (h s c fun ϑ h => H ϑ (.inl h)) (h' s c fun ϑ h => H ϑ (.inr h))

theorem span_le_powerMixtures :
    Submodule.span ℂ (tensorPower n '' {ϑ | IsHalfTheta δ ϑ}) ≤ powerMixtures d δ n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ϑ, ⟨τ, hτ, ι, κ, hι, e⟩, rfl⟩
  exact ⟨{ϑ}, 1, isCompact_singleton, ⟨{τ}, by simpa, isCompact_singleton, ‖κ‖,
    forall_eq.2 ⟨τ, rfl, ι, κ, hι, le_rfl, e⟩⟩, fun s c h => h ϑ rfl⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
