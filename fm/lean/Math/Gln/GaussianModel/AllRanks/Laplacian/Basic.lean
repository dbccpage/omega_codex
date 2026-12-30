import Gln.GaussianModel.AllRanks.Laplacian.Defs
import Gln.GaussianModel.AllRanks.Laplacian.TranslationMeans

noncomputable section
namespace Grand.Laplace
open Set Filter Topology Pointwise Space CappedLatticeSystems

namespace Stage
variable {Ω : Stage} {g h : C(Ω.X, ℝ)} {d ε δ : ℝ} {B O : Set Ω.A} {K K' : Set Ω.V} {U : Set Ω.X} {S P : Ω.Op}

@[fun_prop] theorem tor_continuous : Continuous Ω.tor := isInducing_pt.continuous_iff.2 Ω.continuous_tor

theorem tendsto_tor : Tendsto Ω.tor (𝓝 0) (𝓝 0) := tor_continuous.tendsto' _ _ (map_zero _)

theorem bound_T {U} (b : Ω.W.Bound d h U) (a) : Ω.W.Bound d (Ω.T a • h) fun g => U (Ω.T (-a) • g) :=
  b.comp (γ' := Ω.shift (-a)) (Ω.respects_shift a) (by simp) (by simp)

theorem convex_deg : Convex ℝ {h | Ω.W.Deg h d} := fun g (a : Ω.W.Deg g d) h (b : Ω.W.Deg h d) s t p q e => by
  simpa [abs_of_nonneg, p, q, ← add_mul, e] using (a.smul s).add (b.smul t)

theorem deg_mean (b : Ω.W.Deg h d) (m : Ω.Mean O S) : Ω.W.Deg (S • h) d :=
  m.smul_mem (K := {h | Ω.W.Deg h d}) isClosed_deg convex_deg fun a _ => (bound_T b a).deg

variable (Ω) in
theorem c_le_pt : ∃ K, IsCompact K ∧ ∀ Y, IsOpen Y → K ⊆ Y → ∃ t, ∀ k, ∀ a ∉ Y, Ω.c k (Ω.pt a) ≤ t := by
  obtain ⟨K, c, H⟩ := Ω.c_le
  refine ⟨_, c.image tor_continuous, fun Y o l => ?_⟩
  obtain ⟨U, u, rfl⟩ := isInducing_pt.isOpen_iff.1 o
  exact (H U (u.mem_nhdsSet.2 (by rintro _ ⟨u, m, rfl⟩; exact l ⟨u, m, rfl⟩))).imp fun t h k a => h k _

variable (Ω) in
def peak (t : ℝ) (k : ℕ) : C(Ω.X, ℝ) := (Ω.c k - .const _ t) ⊔ 0

@[simp] theorem peak_apply (t k x) : Ω.peak t k x = max (Ω.c k x - t) 0 := rfl

variable (Ω) in
def Good (S : Ω.Op) : Prop := ∀ ε > 0, ∃ t, ∀ k x, (S • Ω.peak t k) x ≤ ε

theorem Good.mul (G : Ω.Good S) (m : Ω.Mean O P) : Ω.Good (P * S) := fun ε p =>
  (G ε p).imp fun _ l k _ => by rw [mul_smul]; exact m.le fun _ _ => l ..

namespace Weil
variable (w : Ω.Weil K ε)

def weaken (l : K ⊆ K') (e : ε ≤ δ) : Ω.Weil K' δ :=
  { w with degree_le := by linarith [w.degree_le], stable b u := w.stable b (nhdsSet_mono (image_mono l) u) }

theorem deg_le (b k) : (w.w b k).deg ≤ 1 + ε := by rw [Weight.deg, w.w_sys]; exact w.degree_le

theorem exists_le (b : Ω.Bounded B) (u : U ∈ 𝓝ˢ ((fun u => Ω.pt (Ω.tor u)) '' K)) : ∃ C, ∀ b ∈ B, ∀ k x, C ≤ w.w b k x → -b +ᵥ x ∈ U := by
  obtain ⟨j, l⟩ := (w.stable b u).exists
  obtain ⟨C, c⟩ := w.bounded j
  exact ⟨C + 1, fun b m k x h => by_contra fun n => by have := (l b m k _ n).trans (c ..); rw [vadd_neg_vadd] at this; linarith⟩

theorem eventually_one_le_trap (b : Ω.Bounded B) (u : U ∈ 𝓝ˢ ((fun u => Ω.pt (Ω.tor u)) '' K)) :
    ∀ᶠ k in atTop, ∀ b ∈ B, ∀ Z, (∀ x ∈ U, b +ᵥ x ∈ Z) → 1 ≤ (w.w b k).trap Z := by
  obtain ⟨C, l⟩ := w.exists_le b u
  filter_upwards [w.trap C] with k h b m Z z
  exact (h b).trans (Weight.capturedWeight_mono _ fun x i => by simpa using z _ (l b m k x i))

theorem eventually_one_le_innerMass_near (b : Ω.Bounded B) (g : C(Ω.X, ℝ)) (p : 0 < δ) :
    ∀ᶠ k in atTop, ∀ b ∈ B, 1 ≤ (w.w b k).trap {x | ∃ u ∈ K, ∀ a : Ω.A, |g (a +ᵥ x) - g (Ω.pt (a + b + Ω.tor u))| ≤ δ} := by
  filter_upwards [w.eventually_one_le_trap b (U := {x | ∃ u ∈ K, ∀ a : Ω.A, |g (a +ᵥ x) - g (Ω.pt (a + Ω.tor u))| ≤ δ})
    (mem_nhdsSet_iff_forall.2 (forall_mem_image.2 fun u m => (eventually_near_pt g p _).mono fun _ h => ⟨u, m, h⟩))] with k h b m
  exact h b m _ fun x ⟨u, i, l⟩ => ⟨u, i, fun a => by simpa [add_vadd] using l (a + b)⟩

theorem mean_tail_le (m : Ω.Mean O S) (G : Ω.Good S) (b) (p : 0 < δ) : ∀ᶠ j in atTop, ∀ k x, (S • ((w.w b k).fn - (w.w b j).fn)) x ≤ δ := by
  obtain ⟨C, c, H⟩ := w.tame (bounded_of_compact (isCompact_singleton (x := b)))
  obtain ⟨t, l⟩ := G.mul (mean_T (mem_univ (-b))) (δ / C) (by positivity)
  filter_upwards [H t] with j h k x
  refine (m.le_smul (h := C • Ω.T (-b) • Ω.peak t k) (fun x => by simpa using h b rfl k (-b +ᵥ x)) x).trans ?_
  rw [smul_comm S C, smul_smul S, mul_comm S]
  exact (le_div_iff₀' c).1 (l k x)

theorem exists_tendsto (m : Ω.Mean O S) (G : Ω.Good S) (b) : ∃ F, Tendsto (fun k => S • (w.w b k).fn) atTop (𝓝 F) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun δ p => (w.mean_tail_le m G b (half_pos p)).exists.imp fun j h k l => ?_)
  rw [dist_eq_norm, ← smul_sub]
  exact (ContinuousMap.norm_le_of_abs fun x => (abs_of_nonneg (m.ge fun _ _ => sub_nonneg.2 (w.mono b _ l))).trans_le (h k x)).trans_lt (half_lt_self p)

end Stage.Weil

namespace Setting
variable {Ω : Setting} {B O : Set Ω.A} {ε : ℝ}

theorem exists_weil (n : O ∈ 𝓝 0) (p : 0 < ε) : ∃ K U, Nonempty (Ω.Weil K ε) ∧ U ∈ 𝓝ˢ ((fun u => Ω.pt (Ω.tor u)) '' K) ∧ Ω.inf ∉ U ∧
    IsOpen U ∧ Ω.pt ⁻¹' U ⊆ O := by
  rw [isInducing_pt.nhds_eq_comap] at n
  obtain ⟨V, v, l⟩ := n
  obtain ⟨U, s, o, z⟩ := mem_nhds_iff.1 (inter_mem v (compl_singleton_mem_nhds (pt_ne 0)))
  exact ⟨_, U, Ω.weil (Stage.tendsto_tor (continuous_pt.tendsto 0 (o.mem_nhds z))) p, o.mem_nhdsSet.2 (image_subset_iff.2 le_rfl),
    fun h => (s h).2 rfl, o, fun a h => l (s h).1⟩

theorem gap (n : O ∈ 𝓝 0) (b : Ω.Bounded B) : ∃ C, ∀ h d, Ω.W.Deg h d → ∀ b ∈ B, ∀ b' ∈ B, ∀ s t, (∀ y ∈ O, h (Ω.pt (b + y)) ≤ s) →
    (∀ y ∈ O, t ≤ h (Ω.pt (b' + y))) → t - s ≤ C * d := by
  obtain ⟨K, U, ⟨w⟩, u, f, o, l⟩ := exists_weil n (ε := 1 / 4) (by simp)
  obtain ⟨k, H⟩ := (w.eventually_one_le_trap b u).exists
  obtain ⟨M, m⟩ := w.bounded k
  refine ⟨44 * M, fun h d D b i b' i' s t p q => (one_mul _).ge.trans ?_⟩
  have e {Z} (c : IsClosed Z) (z : ∀ y ∈ O, Ω.pt y ∈ Z) (x) (i : x ∈ U) : x ∈ Z :=
    of_pt c (o.mem_nhds i) (ne_of_mem_of_not_mem i f) fun a j => z a (l j)
  refine D.gap (u := w.w b k) (w := w.w b' k) (by simp [w.w_sys]) (by linarith [w.deg_le b k])
    (H b i _ (e (Z := {x | h (b +ᵥ x) ≤ s}) (isClosed_le (by fun_prop) (by fun_prop)) (by simpa)))
    (H b' i' _ (e (Z := {x | t ≤ h (b' +ᵥ x)}) (isClosed_le (by fun_prop) (by fun_prop)) (by simpa))) ?_
  exact ContinuousMap.norm_le_of_abs fun x => abs_sub_le_of_nonneg_of_le (w.nonneg ..) (m ..) (w.nonneg ..) (m ..)

instance far_neBot : Ω.far.NeBot := by
  refine comap_neBot fun U u => by_contra fun e => ?_
  have n : {Ω.inf} ∈ 𝓝 Ω.inf := (eventually_mem_nhds_iff.2 u).mono fun x u => by_contra fun f => of_pt isClosed_empty u f fun a m => e ⟨a, m⟩
  obtain ⟨K, V, ⟨w⟩, v, f, -⟩ := exists_weil (Ω := Ω) univ_mem (ε := 1 / 4) (by simp)
  obtain ⟨j, H⟩ := (w.eventually_one_le_trap (bounded_of_compact (isCompact_singleton (x := 0))) v).exists
  obtain ⟨C, c⟩ := w.top_le n
  obtain ⟨M, m⟩ := w.bounded j
  obtain ⟨k, t⟩ := (w.eventually_one_le_top_superlevel (C + M + 2)).exists
  have a (x) (h : C < w.top k x) : x = Ω.inf := by_contra fun n => (c k x n).not_gt h
  have s (x) (h : C + M + 2 ≤ w.top k x) : x = Ω.inf := a x (by linarith [m 0 x, w.nonneg 0 j x])
  obtain ⟨z, i⟩ : {x | C + M + 2 ≤ w.top k x}.Nonempty := nonempty_iff_ne_empty.2 fun e => by linarith [e ▸ t, (w.top k).innerMass_empty_nonpos]
  let u := w.w 0 j + Ω.W.plain 0 (C + 1)
  have p := (t.trans (Weight.capturedWeight_mono _ s)).trans ((w.top k).trap_le_trap_min_left u (Z := {Ω.inf})
    fun x (h : w.w 0 j x + (C + 1) ≤ _) => a x (by linarith [w.nonneg 0 j x]))
  have q := (H 0 rfl {Ω.inf}ᶜ fun x i => by simpa using ne_of_mem_of_not_mem i f).trans (le_trans (by simp [u]) ((w.top k).trap_le_trap_min_right u (Z := {Ω.inf}ᶜ)
    fun x (h : _ ≤ w.w 0 j x + (C + 1)) e => by rw [e, ← s z i] at h; linarith [m 0 z, i.out]))
  have r := (min (w.top k) u).innerMass_add_le_deg (.singleton Ω.inf) disjoint_compl_right
  rw [Weight.min_deg _ _ (by simp [u, w.w_sys, w.top_sys]), Weight.deg, w.top_sys] at r
  linarith [w.degree_le]

theorem denseRange_pt : DenseRange Ω.pt := fun x => by
  by_cases e : x = Ω.inf
  exacts [e ▸ mem_closure_of_tendsto (b := Ω.far) tendsto_comap (.of_forall mem_range_self),
    of_pt isClosed_closure univ_mem e fun a _ => subset_closure ⟨a, rfl⟩]

theorem le_of_forall_pt {f : Ω.X → ℝ} {r} (h : ∀ a, f (Ω.pt a) ≤ r) (x) (c : Continuous f := by fun_prop) : f x ≤ r :=
  denseRange_pt.induction_on x (isClosed_le c continuous_const) h

instance : (𝓝 (0 : Ω.A)).IsCountablyGenerated := by
  obtain ⟨K, b⟩ := (𝓝 (0 : Ω.V)).exists_antitone_basis
  have w (n) := (Ω.weil (b.mem n) one_pos).some
  let N (p : ℕ × ℕ × ℕ) := {a | p.2.2 < (w p.1).w 0 p.2.1 (Ω.pt a)}
  refine HasBasis.isCountablyGenerated (p := fun p => (N p).Nonempty) (s := fun p => N p - N p) ⟨fun O => ⟨fun o => ?_, fun ⟨p, n, l⟩ =>
    mem_of_superset ((isOpen_lt (by fun_prop) (by fun_prop)).sub_left.mem_nhds n.zero_mem_sub) l⟩⟩
  obtain ⟨O', o, l⟩ := exists_nhds_half_neg o
  obtain ⟨V, v, s⟩ := isInducing_pt.nhds_eq_comap (0 : Ω.A) ▸ o
  obtain ⟨U, u, o, z⟩ := mem_nhds_iff.1 v
  obtain ⟨n, i⟩ := b.mem_iff.1 (Stage.tendsto_tor (continuous_pt.tendsto 0 (o.mem_nhds z)))
  obtain ⟨C, c⟩ := (w n).exists_le (bounded_of_compact (isCompact_singleton (x := 0))) (o.mem_nhdsSet.2 (image_subset_iff.2 i))
  obtain ⟨k, t⟩ := ((w n).trap (⌈C⌉₊ + 1)).exists
  have m (a) (h : a ∈ N (n, k, ⌈C⌉₊)) : a ∈ O' := s (u (by simpa using c 0 rfl k _ ((Nat.le_ceil C).trans h.out.le)))
  refine ⟨(n, k, ⌈C⌉₊), by_contra fun e => ?_, sub_subset_iff.2 fun a p b q => l a (m a p) b (m b q)⟩
  have h (x) := le_of_forall_pt (f := (w n).w 0 k) (r := ⌈C⌉₊) (fun a => not_lt.1 fun h => e ⟨a, h⟩) x
  linarith [((t 0).trans (Weight.capturedWeight_mono _ fun x i => by linarith [h x, i.out])).trans ((w n).w 0 k).innerMass_empty_nonpos]

instance : (uniformity Ω.A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated

instance : NormalSpace (UniformSpace.Completion Ω.A) := letI := UniformSpace.pseudoMetricSpace Ω.A; inferInstance

instance : NormalSpace Ω.V := by
  let := IsTopologicalAddGroup.rightUniformSpace Ω.V
  have := isUniformAddGroup_of_addCommGroup (G := Ω.V)
  have := IsUniformAddGroup.uniformity_countably_generated (α := Ω.V)
  infer_instance

end Grand.Laplace.Setting
