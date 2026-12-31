import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsAlongFilter
import Gln.AbcConjecture.Foundations.JetTheory.Projections

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

theorem cc_near (h : IsClosedConvex K) (ne : K.Nonempty) (a : ℝ) : IsClosedConvex {x | ∃ u ∈ K, dist u x ≤ a} := by
  have k : IsClosedConvexNonempty K := ⟨h.1, h.2, ne⟩
  refine ⟨?_, fun x ⟨u, m, e⟩ y ⟨u', m', e'⟩ t ht => ⟨_, h.2 u m u' m' t ht, (cc₂_dist Iso.id a).2 (u, x) e (u', y) e' t ht⟩⟩
  convert isClosed_le (f := fun x => dist x (proj K x)) (continuous_id.dist (proj_lip k).continuous) (continuous_const (y := a)) using 3 with x
  exact ⟨fun ⟨u, m, e⟩ => (dist_proj_le k x m).trans ((dist_comm _ _).trans_le e), fun e => ⟨_, proj_mem k x, (dist_comm _ _).trans_le e⟩⟩
theorem dist_le_sqrt_two_mul_add_norm {b : ℝ} (d : dist x x' ≤ nrm κ) (h : nrm κ ^ 2 ≤ ip x κ) (e : ip x' κ ≤ b) : dist x κ ≤ √(2 * b) + nrm x' := by
  have a := pow_le_pow_left₀ dist_nonneg d 2
  have c : dist x (κ ⊞₂ x') ≤ √(2 * b) := Real.le_sqrt_of_sq_le (by
    rw [dist_sq_eq] at a ⊢
    rw [nrm_box_sq]
    linarith [coneInner_box_superadditive x κ x', coneInner_comm κ x'])
  linarith [dist_triangle x (κ ⊞₂ x') κ, dist_box_self κ x', dist_comm κ (κ ⊞₂ x')]
theorem cc_pre_iso {C : Set Y} (i : Iso r) (h : IsClosedConvex C) : IsClosedConvex {x | r x ∈ C} :=
  ⟨h.1.preimage i.1.continuous, fun x a y b t ht => by rw [mem_setOf_eq, isometry_geo i.1 _ _ ht]; exact h.2 _ a _ b t ht⟩
theorem Rdg.lim_of {V : Type*} {l : Filter V} [l.NeBot] {Z : V → Type w} [∀ v, MetricSpace (Z v)] [∀ v, Hadamard (Z v)] [∀ v, HCone (Z v)]
    {q : ∀ v, X → Z v} (h : Rdg l K q) {s : ℕ → X} (m : ∀ J, s J ∈ K) {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0))
    (d : ∀ J J', ∀ᶠ v in l, dist (q v (s J)) (q v (s J')) ≤ ε J + ε J') : ∃ x ∈ K, Tendsto s atTop (𝓝 x) := by
  have : CauchySeq s := Metric.cauchySeq_iff.2 fun δ e => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos e)))
    refine ⟨N, fun a ha b hb => ?_⟩
    obtain ⟨v, i, c⟩ := ((h.iso _ (m a) _ (m b)).and (d a b)).exists
    linarith [hN a ha, hN b hb]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete this
  exact ⟨x, h.closed.mem_of_tendsto hx (.of_forall m), hx⟩
theorem Rdg.boxF {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {K : Set X} {V : Type*} {l : Filter V} {Z : V → Type}
    [∀ v, MetricSpace (Z v)] [∀ v, Hadamard (Z v)] [∀ v, HCone (Z v)] {q : ∀ v, X → Z v} (h : Rdg l K q) {ι : Type} {s : Finset ι} {u : ι → X}
    (m : ∀ i ∈ s, u i ∈ K) : JetTheory.finsetBoxSum s u ∈ K ∧ ∀ᶠ v in l, q v (JetTheory.finsetBoxSum s u) = JetTheory.finsetBoxSum s (q v ∘ u) := by
  simp only [JetTheory.finsetBoxSum, ← Finset.mem_toList] at m ⊢
  generalize s.toList = L at m
  induction L with
  | nil => exact ⟨h.cn.zero, h.sh.mono fun _ k => k.zero⟩
  | cons a L ih =>
    obtain ⟨b, d⟩ := ih fun i e => m i (.tail _ e)
    refine ⟨h.cn.box (m a (.head _)) b, ?_⟩
    filter_upwards [d, h.box (m a (.head _)) b] with v d e
    simp only [List.map_cons, List.foldr_cons]; rw [e.1, d]; rfl

end HadamardCones
