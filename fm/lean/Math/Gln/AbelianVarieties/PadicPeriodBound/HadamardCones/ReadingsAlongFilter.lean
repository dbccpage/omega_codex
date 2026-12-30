import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.Arrows

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

namespace Rdg
variable {V : Type*} {l : Filter V} {Z : V → Type w} [∀ v, MetricSpace (Z v)] [∀ v, Hadamard (Z v)] [∀ v, HCone (Z v)]
  {q : ∀ v, X → Z v} {q' : ∀ v, Y → Z v} {C : Set Y}
theorem comp {Z' : V → Type*} [∀ v, MetricSpace (Z' v)] [∀ v, Hadamard (Z' v)] [∀ v, HCone (Z' v)] (h : Rdg l K q)
    {f : ∀ v, Z v → Z' v} (i : ∀ᶠ v in l, Iso (f v)) : Rdg l K fun v x => f v (q v x) := ⟨h.closed, h.cn,
  (i.and h.sh).mono fun _ a => (sh_iso a.1).comp a.2, fun x a y b => (i.and (h.iso x a y b)).mono fun _ k => (k.1.dist_eq _ _).trans k.2⟩
theorem mono (h : Rdg l K q) {l' : Filter V} (e : l' ≤ l) : Rdg l' K q := ⟨h.closed, h.cn, e h.sh, fun x a y b => e (h.iso x a y b)⟩
theorem box (h : Rdg l K q) (a : x ∈ K) (b : y ∈ K) : ∀ᶠ v in l, q v (x ⊞₂ y) = q v x ⊞₂ q v y ∧ ip (q v x) (q v y) = ip x y := (h.sh.and (h.iso x a y b)).mono fun _ k =>
  ⟨map_box k.1.1 k.1.smul k.2, by rw [ip, ip, k.2, k.1.2, k.1.2]⟩
theorem sum (h : Rdg l K q) {s : ℕ → X} {n : ℕ} (m : ∀ i < n, s i ∈ K) : ∀ᶠ v in l, q v (boxSum s n) = boxSum (fun i => q v (s i)) n := by
  induction n with
  | zero => exact h.sh.mono fun _ k => k.zero
  | succ n ih =>
    have m' := fun i (l : i < n) => m i (l.trans n.lt_succ_self)
    filter_upwards [ih m', h.box (h.cn.boxSum m') (m n n.lt_succ_self)] with v a b
    simp only [boxSum]; rw [b.1, a]
theorem eq (h : Rdg l K q) (a : x ∈ K) (b : y ∈ K) (e : ∃ᶠ v in l, q v x = q v y) : x = y := by
  obtain ⟨v, c, d⟩ := (e.and_eventually (h.iso x a y b)).exists
  rw [c, dist_self] at d; exact dist_eq_zero.1 d.symm
variable [CountableInterFilter l]
theorem track (h : Rdg l K q) {T : ∀ v, Set (Z v)} (t : ∀ᶠ v in l, IsClosedConvex (T v)) : IsClosedConvex {x | x ∈ K ∧ ∀ᶠ v in l, q v x ∈ T v} := ⟨isSeqClosed_iff_isClosed.1 fun s x m k =>
  ⟨h.closed.mem_of_tendsto k (.of_forall fun n => (m n).1), by
    filter_upwards [t, h.sh, eventually_countable_forall.2 fun n => (m n).2] with v a b c
    exact a.1.mem_of_tendsto ((b.1.continuous.tendsto x).comp k) (.of_forall c)⟩, fun x a y b s hs => ⟨h.cn.geodesically_convex x a.1 y b.1 s hs, by
    filter_upwards [t, h.sh, h.iso x a.1 y b.1, a.2, b.2] with v c d e f g
    rw [map_geo d.1 e hs]; exact c.2 _ f _ g s hs⟩⟩
theorem track₂ {Z' : V → Type*} [∀ v, MetricSpace (Z' v)] [∀ v, Hadamard (Z' v)] [∀ v, HCone (Z' v)] {q' : ∀ v, Y → Z' v}
    (h : Rdg l K q) (h' : Rdg l C q') {T : ∀ v, Set (Z v × Z' v)} (t : ∀ᶠ v in l, CC₂ (T v)) :
    CC₂ {p : X × Y | p.1 ∈ K ∧ p.2 ∈ C ∧ ∀ᶠ v in l, (q v p.1, q' v p.2) ∈ T v} := ⟨isSeqClosed_iff_isClosed.1 fun s x m k =>
  ⟨h.closed.mem_of_tendsto k.fst_nhds (.of_forall fun n => (m n).1), h'.closed.mem_of_tendsto k.snd_nhds (.of_forall fun n => (m n).2.1), by
    filter_upwards [t, h.sh, h'.sh, eventually_countable_forall.2 fun n => (m n).2.2] with v a b b' c
    exact a.1.mem_of_tendsto (((b.1.continuous.tendsto _).comp k.fst_nhds).prodMk_nhds ((b'.1.continuous.tendsto _).comp k.snd_nhds))
      (.of_forall c)⟩, fun x a y b s hs => ⟨h.cn.geodesically_convex _ a.1 _ b.1 s hs, h'.cn.geodesically_convex _ a.2.1 _ b.2.1 s hs, by
    filter_upwards [t, h.sh, h'.sh, h.iso _ a.1 _ b.1, h'.iso _ a.2.1 _ b.2.1, a.2.2, b.2.2] with v c d d' e e' f g
    rw [map_geo d.1 e hs, map_geo d'.1 e' hs]; exact c.2 _ f _ g s hs⟩⟩
theorem av (h : Rdg l K q) {E' : ∀ v, IsometryFamily (Z v)} (o : E.orb x ⊆ K)
    (e : ∀ σ ∈ E.S, ∀ᶠ v in l, ∃ σ' ∈ (E' v).S, ∀ z, q v (σ z) = σ' (q v z)) :
    ∀ᶠ v in l, q v (E.av x) ∈ (E' v).Fix → (E' v).av (q v x) = q v (E.av x) := by
  have k := IsometryFamily.average_mem_of_closedConvex (E := E) (x := x) (h.track (T := fun v => {z | ∀ m ∈ (E' v).Fix, ip (q v x) m ≤ ip z m})
    (.of_forall fun v => IsClosedConvex.all fun m => IsClosedConvex.all fun _ => closedConvex_setOf_le_inner₂ m _)) fun y m => ⟨o m, by
      induction m with
      | refl => exact .of_forall fun _ _ _ => le_rfl
      | step a _ ih =>
        filter_upwards [ih, e _ a] with v b ⟨σ', a', c⟩ m f
        rw [c, (IsometryFamily.norm_eq_and_inner_fixed_eq_of_mem_orbit (IsometryFamily.Orb.step a' IsometryFamily.Orb.refl)).2 m f]; exact b m f⟩
  filter_upwards [k.2, h.sh] with v a b f
  exact IsometryFamily.mean_eq_of_inner_fixed_le f (by rw [b.2, ← (E.norm_mean_le_and_inner_mean_eq_sq x).2]; exact b.inner_le_inner_map₂ _ _) a
variable [l.NeBot]
theorem lim (h : Rdg l K q) {s : ℕ → X} (m : ∀ J, s J ∈ K) {k : ∀ v, Z v} {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0))
    (d : ∀ J, ∀ᶠ v in l, dist (q v (s J)) (k v) ≤ ε J) : ∃ x ∈ K, Tendsto s atTop (𝓝 x) ∧ ∀ᶠ v in l, q v x = k v := by
  have : CauchySeq s := Metric.cauchySeq_iff.2 fun δ e => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos e)))
    refine ⟨N, fun a ha b hb => ?_⟩
    obtain ⟨v, i, c, c'⟩ := ((h.iso _ (m a) _ (m b)).and ((d a).and (d b))).exists
    linarith [dist_triangle_right (q v (s a)) (q v (s b)) (k v), hN a ha, hN b hb]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete this
  refine ⟨x, h.closed.mem_of_tendsto hx (.of_forall m), hx, ?_⟩
  filter_upwards [h.sh, eventually_countable_forall.2 d] with v a b
  exact dist_le_zero.1 (le_of_tendsto_of_tendsto' (((a.1.continuous.tendsto x).comp hx).dist tendsto_const_nhds) t b)
theorem pass (h : Rdg l K q) (h' : Rdg l C q') {C' : Set Y} (c : IsClosedConvex C') (s : C' ⊆ C) :
    IsClosedConvex {x | x ∈ K ∧ ∃ y ∈ C', ∀ᶠ v in l, q' v y = q v x} := ⟨isSeqClosed_iff_isClosed.1 fun u x m k => by
  choose m y a b using m
  obtain ⟨z, -, t, e⟩ := h'.lim (k := fun v => q v x) (fun n => s (a n)) (tendsto_iff_dist_tendsto_zero.1 k) fun n =>
    ((b n).and h.sh).mono fun v d => by simpa [d.1] using d.2.1.dist_le_mul (u n) x
  exact ⟨h.closed.mem_of_tendsto k (.of_forall m), z, c.1.mem_of_tendsto t (.of_forall a), e⟩,
  fun x ⟨a, y, m, e⟩ x' ⟨a', y', m', e'⟩ t ht => ⟨h.cn.geodesically_convex x a x' a' t ht, _, c.2 y m y' m' t ht, by
    filter_upwards [h.sh, h'.sh, h.iso x a x' a', h'.iso y (s m) y' (s m'), e, e'] with v d d' i i' f f'
    rw [map_geo d.1 i ht, map_geo d'.1 i' ht, f, f']⟩⟩
end Rdg

end HadamardCones
