import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.Basic
noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter Topology MeasureTheory Metric
open scoped BoundedContinuousFunction Pointwise
variable {Z : Flow} {φ ψ χ f : Z → ℝ}

namespace lipschitzCompactSupport
theorem ae_eq_zero (i : LocallyIntegrable f) (h : ∀ φ ∈ lipschitzCompactSupport Z, ∫ z, φ z * f z = 0) : f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' i fun s k => ?_
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simp
  let φ (r : ℝ) (z : Z) := max (1 - r * infDist z s) 0
  have m {r} (l : 1 ≤ r) : φ r ∈ lipschitzCompactSupport Z := ⟨⟨_, ((LipschitzWith.const 1).sub ((lipschitzWith_smul r).comp (lipschitz_infDist_pt s))).max_const 0⟩,
    .intro (k.cthickening (r := 1)) fun z n => max_eq_right <| sub_nonpos.2 <| one_le_mul_of_one_le_of_one_le l <| not_lt.1 fun l =>
      n (thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt ne).2 l))⟩
  rw [← integral_indicator k.measurableSet]
  have far := eventually_ge_atTop (1 : ℝ)
  refine tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence (F := fun r z => φ r z * f z) _
    (far.mono fun r l => (integrable (m l) i).1) (far.mono fun r l => .of_forall fun z => ?_) (integrable (m le_rfl) i).norm
    (.of_forall fun z => tendsto_nhds_of_eventually_eq ?_)) (tendsto_nhds_of_eventually_eq (far.mono fun r l => h _ (m l)))
  · simp only [norm_mul, φ, Real.norm_of_nonneg (le_max_right _ _)]
    gcongr; exact infDist_nonneg
  by_cases n : z ∈ s
  · simp [φ, n, infDist_zero_of_mem n]
  filter_upwards [(tendsto_id.atTop_mul_const ((k.isClosed.notMem_iff_infDist_pos ne).1 n)).eventually_ge_atTop 1] with r (l : 1 ≤ r * _)
  simp [φ, n, l]

theorem abs_mean_sub_le (m : φ ∈ lipschitzCompactSupport Z) (p : ∀ z, 0 ≤ φ z) (o : ∫ z, φ z = 1) (c : Continuous f) {a ε : ℝ} (h : ∀ z ∈ tsupport φ, |f z - a| ≤ ε) :
    |(∫ z, φ z * f z) - a| ≤ ε := by
  have i (a : ℝ) := integrable m (locallyIntegrable_const a)
  have := norm_integral_le_of_norm_le (f := fun z => φ z * f z - φ z * a) (i ε) <| .of_forall fun z => by
    by_cases e : φ z = 0
    · simp [e]
    · rw [← mul_sub]; exact norm_mul_le_of_le (abs_of_nonneg (p z)).le (h z (subset_tsupport _ e))
  simpa [integral_sub (integrable m c.locallyIntegrable) (i a), integral_mul_const, o] using this

def pairing {P W : Submodule ℝ (Z → ℝ)} (p : P ≤ lipschitzCompactSupport Z) (w : ∀ f ∈ W, Continuous f) : P →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  have i (φ : P) (f : W) := integrable (p φ.2) (w f f.2).locallyIntegrable
  .mk₂ ℝ (fun φ f => ∫ z, φ.1 z * f.1 z) (fun _ _ _ => by simp [add_mul, integral_add, i]) (by simp [mul_assoc, integral_const_mul])
    (fun _ _ _ => by simp [mul_add, integral_add, i]) fun c _ _ => by simp [mul_left_comm _ c, integral_const_mul]

theorem exists_orbit (m : χ ∈ lipschitzCompactSupport Z) : ∃ u : Z → Z →ᵇ ℝ, Continuous u ∧ ∀ σ, ⇑(u σ) = fun z => χ (σ⁻¹ * z) := by
  obtain ⟨K, l⟩ := m.1
  refine ⟨fun σ => ofCompactSupport _ (lipschitzCompactSupport.continuous (left m σ⁻¹)) (left m σ⁻¹).2, (LipschitzWith.of_dist_le_mul (K := K) fun a b =>
    (BoundedContinuousFunction.dist_le (by positivity)).2 fun z => ?_).continuous, fun _ => rfl⟩
  exact (l.dist_le_mul (a⁻¹ * z) (b⁻¹ * z)).trans (by simp)
end lipschitzCompactSupport

structure IsMeasure (t : (Z → ℝ) → ℝ) : Prop where
  add : ∀ φ ∈ lipschitzCompactSupport Z, ∀ ψ ∈ lipschitzCompactSupport Z, t (φ + ψ) = t φ + t ψ
  smul (c : ℝ) : ∀ ψ ∈ lipschitzCompactSupport Z, t (c • ψ) = c * t ψ
  bounded (K) : IsCompact K → ∃ C, ∀ ψ ∈ lipschitzCompactSupport Z, tsupport ψ ⊆ K → (∀ z, |ψ z| ≤ 1) → |t ψ| ≤ C

namespace IsMeasure
variable {t : (Z → ℝ) → ℝ} (h : IsMeasure t)
include h

theorem exists_extension {K : Set Z} (k : IsCompact K) : ∃ T : (Z →ᵇ ℝ) →L[ℝ] ℝ, ∀ ψ : Z →ᵇ ℝ, ⇑ψ ∈ lipschitzCompactSupport Z → (∀ z ∉ K, ψ z = 0) → T ψ = t ψ := by
  let P : Submodule ℝ (Z →ᵇ ℝ) := (lipschitzCompactSupport Z ⊓ .pi Kᶜ fun _ => ⊥).comap (⟨⟨(⇑·), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (Z →ᵇ ℝ) →ₗ[ℝ] _)
  let l : P →ₗ[ℝ] ℝ := ⟨⟨fun ψ => t ψ.1, fun φ ψ => h.add _ φ.2.1 _ ψ.2.1⟩, fun c ψ => h.smul c _ ψ.2.1⟩
  obtain ⟨C, b⟩ := h.bounded K k
  have bound := LinearMap.bound_of_ball_bound (𝕜 := ℝ) (E := P) one_pos C l fun ψ m =>
    b _ ψ.2.1 (closure_minimal (Function.support_subset_iff'.2 ψ.2.2) k.isClosed) fun z => (ψ.1.norm_coe_le_norm z).trans (mem_ball_zero_iff.1 m).le
  obtain ⟨T, e, -⟩ := exists_extension_norm_eq P (l.mkContinuousOfExistsBound bound)
  exact ⟨T, fun ψ a b => e ⟨ψ, a, b⟩⟩

theorem continuous (m : χ ∈ lipschitzCompactSupport Z) : Continuous fun σ => t fun z => χ (σ⁻¹ * z) := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨u, c, e⟩ := lipschitzCompactSupport.exists_orbit m
  obtain ⟨T, k⟩ := h.exists_extension ((isCompact_closedBall x 1).mul m.2)
  refine (T.continuous.comp c).continuousAt.congr (mem_of_superset (closedBall_mem_nhds x one_pos) fun σ b => ?_)
  have := k (u σ)
  rw [e] at this
  exact this (lipschitzCompactSupport.left m _) fun z n => by_contra fun s => n ⟨σ, b, _, subset_tsupport _ s, by simp⟩

theorem eq_zero (m : ψ ∈ lipschitzCompactSupport Z) (o : ∀ χ ∈ lipschitzCompactSupport Z, ∫ σ, ψ σ * t (fun z => χ (σ⁻¹ * z)) = 0) : t ψ = 0 := by
  have d := lipschitzCompactSupport.continuous m
  obtain ⟨T, k⟩ := h.exists_extension (IsCompact.mul m.2 (isCompact_closedBall (1 : Z) 1))
  obtain ⟨K, l⟩ := m.1
  by_contra n
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt (abs_pos.2 n) (‖T‖ * K)
  obtain ⟨χ, x, nn, s, one⟩ := lipschitzCompactSupport.exists_bump (inter_mem (closedBall_mem_nhds (1 : Z) one_pos) (closedBall_mem_nhds 1 p))
  obtain ⟨u, c, e⟩ := lipschitzCompactSupport.exists_orbit x
  have i : Integrable fun σ => ψ σ • u σ := (d.smul c).integrable_of_hasCompactSupport (HasCompactSupport.smul_right m.2)
  have z : T (∫ σ, ψ σ • u σ) = 0 := by
    rw [← T.integral_comp_comm i, ← o χ x]
    congr with σ
    by_cases b : ψ σ = 0
    · simp [b]
    have := k (u σ)
    rw [e] at this
    simp [this (lipschitzCompactSupport.left x _) fun z n => by_contra fun a => n ⟨σ, subset_tsupport _ b, _, (s (subset_tsupport _ a)).1, by simp⟩]
  have near : ‖(∫ σ, ψ σ • u σ) - ofCompactSupport ψ d m.2‖ ≤ K * ε := (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => by
    have : (∫ σ, ψ σ • u σ) z = ∫ y, χ y * ψ (z / y) := by
      refine ((BoundedContinuousFunction.evalCLM ℝ z).integral_comp_comm i).symm.trans ?_
      rw [← integral_div_left_eq_self _ volume z]
      simp [e, div_eq_mul_inv, mul_comm (ψ _)]
    rw [BoundedContinuousFunction.sub_apply, this]
    exact lipschitzCompactSupport.abs_mean_sub_le x nn one (by fun_prop) fun y a => l.dist_le_mul_of_le (x := z / y) (y := z) <| by
      simpa only [← dist_div_left z y 1, div_one] using mem_closedBall.1 (s a).2
  have := T.le_opNorm_of_le near
  rw [map_sub, z, k (ofCompactSupport ψ d m.2) m fun z n => by_contra fun a => n ⟨z, subset_tsupport ψ a, 1, by simp, by simp⟩,
    zero_sub, norm_neg, ← mul_assoc] at this
  exact lt.not_ge this
end IsMeasure
end FormsAsCovers.Close
