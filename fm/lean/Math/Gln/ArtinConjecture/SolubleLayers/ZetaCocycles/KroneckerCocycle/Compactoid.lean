import Mathlib
open Filter Topology
namespace ArtinSoluble.Z.K.CompactoidLinearLimit
variable {W I : Type*} [CommRing W] (l : Filter I) (L : (I → W) →ₗ[W] W) {F C : Type*} [NormedField F] [Algebra W F]
  [NormedField C] [Algebra W C]

def Fin' (y : I → F) (z : F) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (c : m → F) (a : m → I → W), (∀ i, ∑ j, a j i • c j = y i) ∧ ∑ j, L (a j) • c j = z

def Lim (y : I → F) (z : F) : Prop := ∀ ε > 0, ∃ y' z', Fin' L y' z' ∧ (∀ᶠ i in l, ‖y i - y' i‖ ≤ ε) ∧ ‖z - z'‖ ≤ ε

variable (W) in
def Tame (y : I → F) : Prop := ∀ ε > 0, ∃ N : Submodule W F, N.FG ∧ ∀ᶠ i in l, ∃ z ∈ N, ‖y i - z‖ ≤ ε

variable {l L} {y y' : I → F} {z z' : F}

theorem Fin'.add : Fin' L y z → Fin' L y' z' → Fin' L (fun i => y i + y' i) (z + z') :=
  fun ⟨m, _, c, a, h, e⟩ ⟨m', _, c', a', h', e'⟩ => ⟨m ⊕ m', inferInstance, Sum.elim c c', Sum.elim a a', by simp [*]⟩

theorem Fin'.map (f : F →ₗ[W] C) : Fin' L y z → Fin' L (fun i => f (y i)) (f z) :=
  fun ⟨m, i, c, a, h, e⟩ => ⟨m, i, fun j => f (c j), a, by simp [← h, ← e]⟩

theorem Fin'.lim (h : Fin' L y z) : Lim l L y z := fun ε hε => ⟨y, z, h, by simp [hε.le]⟩

theorem fin_smul (a : I → W) (c : F) : Fin' L (fun i => a i • c) (L a • c) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => a, by simp⟩

theorem Lim.map (h : Lim l L y z) (f : F →ₗ[W] C) (hf : Continuous f) : Lim l L (fun i => f (y i)) (f z) := fun ε hε => by
  obtain ⟨δ, hδ, e⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 (hf.tendsto' 0 0 f.map_zero) ε hε
  simp only [mem_closedBall_zero_iff] at e
  obtain ⟨y', z', h1, h2, h3⟩ := h δ hδ
  exact ⟨_, _, h1.map f, h2.mono fun i hi => by simpa using e _ hi, by simpa using e _ h3⟩

theorem Lim.mul (h : Lim l L y z) (c : F) : Lim l L (fun i => c * y i) (c * z) :=
  h.map (LinearMap.mulLeft W c) (continuous_const.mul continuous_id)

variable [IsUltrametricDist F] [IsUltrametricDist C]

theorem add_le {a b : F} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem Lim.add (h : Lim l L y z) (h' : Lim l L y' z') : Lim l L (fun i => y i + y' i) (z + z') := fun ε hε => by
  obtain ⟨_, _, h1, h2, h3⟩ := h ε hε; obtain ⟨_, _, h4, h5, h6⟩ := h' ε hε
  refine ⟨_, _, h1.add h4, ?_⟩
  simp only [add_sub_add_comm]
  exact ⟨(h2.and h5).mono fun i e => add_le e.1 e.2, add_le h3 h6⟩

theorem Lim.closed (h : ∀ ε > 0, ∃ y' z', Lim l L y' z' ∧ (∀ᶠ i in l, ‖y i - y' i‖ ≤ ε) ∧ ‖z - z'‖ ≤ ε) : Lim l L y z := fun ε hε => by
  obtain ⟨_, _, h1, h2, h3⟩ := h ε hε; obtain ⟨_, _, h4, h5, h6⟩ := h1 ε hε
  exact ⟨_, _, h4, (h2.and h5).mono fun i e => by simpa using add_le e.1 e.2, by simpa using add_le h3 h6⟩

theorem Lim.congr (h : Lim l L y z) (e : ∀ᶠ i in l, y i = y' i) : Lim l L y' z :=
  .closed fun ε hε => ⟨y, z, h, e.mono fun i e => by simp [e, hε.le], by simp [hε.le]⟩

variable (l L F) in
def graph : Submodule F ((I → F) × F) where
  carrier := {g | Lim l L g.1 g.2}
  add_mem' := Lim.add
  zero_mem' := show Lim l L (fun _ => (0 : F)) 0 by simpa using (fin_smul (L := L) 0 (0 : F)).lim
  smul_mem' c _ h := Lim.mul h c

theorem Lim.tsum [CompleteSpace F] {A : Type*} {t : A → F} (ht : Tendsto t cofinite (𝓝 0)) {y : A → I → F} {z : A → F}
    (h : ∀ a, Lim l L (y a) (z a)) {r : ℝ} (hy : ∀ i a, ‖y a i‖ ≤ r) (hz : ∀ a, ‖z a‖ ≤ r) :
    Lim l L (fun i => ∑' a, t a * y a i) (∑' a, t a * z a) := .closed fun ε hε => by
  have t0 : Tendsto (fun a => ‖t a‖ * r) cofinite (𝓝 0) := by simpa using ht.norm.mul_const r
  have hs := eventually_cofinite.1 (t0.eventually (ge_mem_nhds hε))
  have key (u : A → F) (hu : ∀ a, ‖u a‖ ≤ r) : ‖∑' a, t a * u a - ∑ a ∈ hs.toFinset, t a * u a‖ ≤ ε := by
    have le (a) : ‖t a * u a‖ ≤ ‖t a‖ * r := by rw [norm_mul]; gcongr; exact hu a
    rw [← (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm le t0)).sum_add_tsum_subtype_compl hs.toFinset,
      add_sub_cancel_left]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun a => (le a).trans (by simpa using a.2)
  have := (graph l L F).sum_mem (t := hs.toFinset) (f := fun a => (fun i => t a * y a i, t a * z a)) fun a _ => (h a).mul _
  rw [← prod_mk_sum, Finset.sum_fn] at this
  exact ⟨_, _, this, .of_forall fun i => key _ (hy i), key _ hz⟩

def ball (hW : ∀ a : W, ‖algebraMap W F a‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) : Submodule W F where
  carrier := {z | ‖z‖ ≤ r}
  add_mem' := add_le
  zero_mem' := by simpa
  smul_mem' a z h := by
    rw [Set.mem_setOf_eq, Algebra.smul_def, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hW a)).trans h

variable [IsNoetherianRing W]

theorem Lim.tame (hW : ∀ a : W, ‖algebraMap W C a‖ ≤ 1) (f : F →ₗ[W] C) (hf : ∀ x, ‖f x‖ = ‖x‖) {z : C}
    (h : Lim l L (fun i => f (y i)) z) : Tame W l y := fun ε hε => by
  obtain ⟨y', _, ⟨m, _, c, a, e, -⟩, h2, -⟩ := h ε hε
  obtain ⟨r, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian ((LinearMap.range f ⊔ ball hW hε.le).comap (Fintype.linearCombination W c)))
  have mem (u) : u ∈ LinearMap.range f ⊔ ball hW hε.le ↔ ∃ x, u - f x ∈ ball hW hε.le := by
    simp [Submodule.mem_sup, ← eq_sub_iff_add_eq']
  choose x hx using fun j => (mem _).1 (hb.le (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨_, Submodule.fg_span (Set.finite_range x), h2.mono fun i hi => ?_⟩
  have e : Fintype.linearCombination W c (a · i) = y' i := e i
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun W).1
    (hb.ge (x := (a · i)) ((mem _).2 ⟨y i, by rw [e]; rwa [norm_sub_rev] at hi⟩))
  refine ⟨_, (Submodule.mem_span_range_iff_exists_fun W).2 ⟨w, rfl⟩, ?_⟩
  have := add_le hi ((ball hW hε.le).sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (w j) (hx j))
  rw [← hf]; simpa [← e, ← hw, smul_sub] using this

variable (hL : ∀ a w, (∀ᶠ i in l, a i = w) → L a = w)
include hL

theorem Fin'.mem (h : Fin' L y z) {N : Submodule W F} (hN : ∀ᶠ i in l, y i ∈ N) : z ∈ N := by
  obtain ⟨m, _, c, a, e, rfl⟩ := h
  obtain ⟨r, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (N.comap (Fintype.linearCombination W c)))
  choose! w hw using fun i (hi : y i ∈ N) =>
    (Submodule.mem_span_range_iff_exists_fun W).1 (hb.ge (x := (a · i)) (by rw [← e] at hi; exact hi))
  refine hb.le (x := fun j => L (a j)) ((Submodule.mem_span_range_iff_exists_fun W).2 ⟨fun s => L (w · s), funext fun j => ?_⟩)
  have := hL (∑ s, b s j • (w · s) - a j) 0 (hN.mono fun i hi => by simpa [sub_eq_zero, mul_comm] using congrFun (hw i hi) j)
  simpa [sub_eq_zero, mul_comm] using this

variable (hW : ∀ a : W, ‖algebraMap W F a‖ ≤ 1)
include hW

theorem Lim.norm_le (h : Lim l L y z) {r : ℝ} (h0 : 0 ≤ r) (hr : ∀ᶠ i in l, ‖y i‖ ≤ r) : ‖z‖ ≤ r :=
  le_of_forall_gt_imp_ge_of_dense fun ε hε => by
    obtain ⟨y', z', h1, h2, h3⟩ := h ε (h0.trans_lt hε)
    let B := ball hW (h0.trans hε.le)
    exact (B.sub_mem_iff_left (h1.mem hL ((h2.and hr).mono fun i e => (B.sub_mem_iff_right (e.2.trans hε.le)).1 e.1))).1 h3

theorem Lim.dist_le (h : Lim l L y z) (h' : Lim l L y' z') {r : ℝ} (h0 : 0 ≤ r) (hr : ∀ᶠ i in l, ‖y i - y' i‖ ≤ r) : ‖z - z'‖ ≤ r :=
  Lim.norm_le hL hW ((graph l L F).sub_mem (x := (y, z)) (y := (y', z')) h h') h0 hr

theorem Lim.unique (h : Lim l L y z) (h' : Lim l L y z') : z = z' := by
  simpa [sub_eq_zero] using h.dist_le hL hW h' le_rfl

variable [CompleteSpace F]

theorem Tame.exists_lim (h : Tame W l y) : ∃ z, Lim l L y z := by
  have (r : ℕ) : ∃ y' z', Fin' L y' z' ∧ ∀ᶠ i in l, ‖y i - y' i‖ ≤ 1 / (r + 1) := by
    obtain ⟨N, fg, e⟩ := h (1 / (r + 1)) (by positivity)
    obtain ⟨m, c, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
    simp only [Submodule.mem_span_range_iff_exists_fun, exists_exists_eq_and] at e
    obtain ⟨a, ha⟩ := Filter.skolem.1 e
    exact ⟨_, _, ⟨_, _, c, fun j i => a i j, fun _ => rfl, rfl⟩, ha⟩
  choose u v h1 h2 using this
  have le (r s : ℕ) (h : r ≤ s) : ‖v s - v r‖ ≤ 1 / (r + 1) := (h1 s).lim.dist_le hL hW (h1 r).lim (by positivity)
    (((h2 r).and (h2 s)).mono fun i e => by
      rw [← sub_add_sub_cancel _ (y i)]; exact add_le (by rw [norm_sub_rev]; exact e.2.trans (by gcongr)) e.1)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := v) _
    (fun r s h => by rw [dist_eq_norm']; exact le r s h) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨z, fun ε hε => ?_⟩
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  exact ⟨_, _, h1 r, (h2 r).mono fun i e => e.trans hr.le,
    (le_of_tendsto (hz.sub_const _).norm (eventually_atTop.2 ⟨r, le r⟩)).trans hr.le⟩

theorem exists_linear : ∃ Λ : (I → F) →ₗ[F] F, ∀ y z, Lim l L y z → Λ y = z := by
  have e := (graph l L F).toLinearPMap_graph_eq fun g hg e => by
    simpa using Lim.norm_le hL hW hg le_rfl (by simp [e])
  obtain ⟨Λ, hΛ⟩ := (graph l L F).toLinearPMap.toFun.exists_extend
  refine ⟨Λ, fun y z h => ?_⟩
  obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 (e.ge (x := (y, z)) h)
  exact LinearMap.congr_fun hΛ x

end ArtinSoluble.Z.K.CompactoidLinearLimit
