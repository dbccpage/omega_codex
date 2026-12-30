import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.WittLinearity

open Filter Topology WittVector

noncomputable section
namespace ArtinSoluble.P.Bdry
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C}
  {m n : ℕ} {s c d : Finset C} {M M' : ℝ}

theorem padicInt_mem' (B : Boundary p C) (x : ℤ_[p]) : algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ x) ∈ Set.range B.j :=
  have := B.ultraC
  PadicInt.denseRange_natCast.induction_on (p := fun x : ℤ_[p] => algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ x) ∈ Set.range B.j) x
    ((emb_boundary_j B).isClosed.preimage ((continuous_algebraMap _ _).comp ((continuous_algebraMap _ _).comp continuous_subtype_val)))
    fun n => ⟨n, by simp⟩

theorem isIntegral_of_le (B : Boundary p C) {x : PadicAlgCl p} (h : ‖x‖ ≤ 1) : B.j.IsIntegralElem (algebraMap _ C x) := by
  have mo := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have le := (spectralValue_le_one_iff mo).1 h
  obtain ⟨P, e, -, m⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := B.j) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
    rw [Polynomial.coeff_map]; exact padicInt_mem' B ⟨_, le n⟩) (mo.map ((algebraMap (PadicAlgCl p) C).comp (algebraMap ℚ_[p] _)))
  exact ⟨P, m, by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]⟩

variable (B) in
abbrev AdjoinedIntegerSubring (s : Finset C) : Subring C := Subring.closure (Set.range B.j ∪ s)

theorem exists_gens (hs : ∀ c ∈ s, B.j.IsIntegralElem c) : (∀ y ∈ AdjoinedIntegerSubring B s, B.j.IsIntegralElem y) ∧
    ∃ (N : ℕ) (g : Fin N → C), (∀ i, g i ∈ AdjoinedIntegerSubring B s) ∧ ∀ y ∈ AdjoinedIntegerSubring B s, ∃ w, comb B.j g w = y := by
  have := B.ultraC
  let _ := B.j.toAlgebra
  have e : ∀ y, y ∈ Algebra.adjoin (WittVector p B.k) (s : Set C) ↔ y ∈ AdjoinedIntegerSubring B s := fun y => Algebra.mem_adjoin_iff
  have fg := fg_adjoin_of_finite (R := WittVector p B.k) s.finite_toSet hs
  obtain ⟨N, g, h⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  exact ⟨fun y hy => IsIntegral.of_mem_of_fg _ fg y ((e y).2 hy), N, g, fun i => (e _).1 (h.le (Submodule.subset_span ⟨i, rfl⟩)), fun y hy =>
    ((Submodule.mem_span_range_iff_exists_fun _).1 (h.ge ((e y).2 hy))).imp fun w h => by
      rw [← h, comb_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

theorem exists_lattice (hs : ∀ c ∈ s, B.j.IsIntegralElem c) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → C), Orth p e ∧ (∀ i, IsAlgebraic B.j.range (e i)) ∧ ∀ y ∈ AdjoinedIntegerSubring B s, ∃ w, comb B.j e w = y := by
  classical
  have := B.ultraC
  obtain ⟨int, N, g, hg, sp⟩ := exists_gens hs
  obtain ⟨ι, _, e, o, a, h⟩ := (emb_boundary_j B).exists_orth ((emb_boundary_j B).residue B.dense) (Subalgebra.algebraicClosure B.j.range C).toSubring
    (fun x => isAlgebraic_algebraMap (B.j.rangeRestrict x)) (isAlgebraic_nat (R := B.j.range) p).inv (Finset.univ.image g) <|
    Finset.forall_mem_image.2 fun i _ => IsIntegral.isAlgebraic <| (int _ (hg i)).elim fun P h =>
      ⟨P.map B.j.rangeRestrict, h.1.map _, by rw [Polynomial.eval₂_map]; exact h.2⟩
  choose z hz using fun k => h (g k) (by simp)
  refine ⟨ι, inferInstance, e, o, a, fun y hy => ?_⟩
  obtain ⟨w, rfl⟩ := sp y hy
  exact ⟨∑ k, w k • z k, by simp only [map_sum, comb_smul, hz]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩

theorem O_le (S : AddSubgroup B.F) (h : ∀ z, ∀ y ∈ AdjoinedIntegerSubring B s, B.wit z * algebraMap C B.F y ∈ S) : ∀ x ∈ B.O s, x ∈ S := fun x hx => by
  refine (AddSubgroup.closure_le S).2 (fun x hx => ?_) (Subring.mem_closure_iff.1 hx)
  suffices ∃ z, ∃ y ∈ AdjoinedIntegerSubring B s, B.wit z * algebraMap C B.F y = x from let ⟨z, y, m, e⟩ := this; e ▸ h z y m
  refine Submonoid.closure_induction ?_ ⟨1, 1, one_mem _, by simp⟩ ?_ hx
  · rintro _ (⟨z, rfl⟩ | ⟨y, m, rfl⟩)
    exacts [⟨z, 1, one_mem _, by simp⟩, ⟨1, y, Subring.subset_closure (.inr m), by simp⟩]
  · rintro _ _ - - ⟨z, y, m, rfl⟩ ⟨z', y', m', rfl⟩
    exact ⟨z * z', _, mul_mem m m', by simp only [map_mul]; ring⟩

theorem closed_O (hs : ∀ c ∈ s, B.j.IsIntegralElem c) : IsClosed (B.O s : Set B.F) := by
  obtain ⟨ι, _, e, o, -, sp⟩ := exists_lattice hs
  refine (o.toF B).isClosed (emb_boundary_witt B) _ (fun x => Subring.subset_closure (.inl ⟨x, rfl⟩)) (O_le (comb B.wit _).range fun z y hy => ?_)
  obtain ⟨w, rfl⟩ := sp y hy
  exact ⟨z • fun i => WittVector.map B.jT (w i), by rw [comb_smul]; simp [comb, B.witt_map_eq_algebraMap]⟩

theorem O_le_one (hs : ∀ c ∈ s, B.j.IsIntegralElem c) : ∀ x ∈ B.O s, ‖x‖ ≤ 1 := O_le (unitBall B.F).toAddSubgroup fun z y hy => by
  have := B.ultraC
  refine nmul (B.norm_witt_le_one z) ((norm_algebraMap' _ _).trans_le (not_lt.1 fun l => ?_))
  obtain ⟨-, N, g, -, sp⟩ := exists_gens hs
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ i, ‖g i‖) l
  obtain ⟨w, e⟩ := sp _ (pow_mem hy n)
  rw [← norm_pow, ← e, comb_apply] at hn
  exact hn.not_ge (norm_sum_le_of_le _ fun i _ => nmul' le_rfl (B.norm_j _))

theorem ball_add {x y : B.F} (hx : x ∈ B.ball m c M) (hy : y ∈ B.ball m c M) : x + y ∈ B.ball m c M := by
  obtain ⟨x, h, rfl⟩ := hx; obtain ⟨y, k, rfl⟩ := hy
  exact ⟨x + y, fun a => ⟨((gr (h a).1).add (gr (k a).1)).conv, Bd.add (h a).2 (k a).2⟩, by simp [Finset.sum_add_distrib]⟩

theorem ball_zero (h0 : 0 ≤ M) : 0 ∈ B.ball m c M := ⟨0, fun _ => ⟨ConvergentRingGraph.zero.conv, Bd.zero h0⟩, by simp⟩

theorem ball_sum {ι : Type} {t : Finset ι} {e : ι → C} {z : ι → WittVector p B.T} (h0 : 0 ≤ M)
    (h : ∀ i ∈ t, e i ∈ c ∧ B.Conv m (z i) ∧ Bd m M (z i)) : ∑ i ∈ t, e i • B.wit (z i) ∈ B.ball m c M := by
  classical
  refine Finset.sum_induction _ (· ∈ B.ball m c M) (fun _ _ => ball_add) (ball_zero h0) fun i hi =>
    ⟨fun a => if a = e i then z i else 0, fun a => ?_, by simp [apply_ite B.wit, (h i hi).1]⟩
  dsimp only; split_ifs
  exacts [(h i hi).2, ⟨ConvergentRingGraph.zero.conv, Bd.zero h0⟩]

theorem ball_mono (l : c ⊆ d) (g : M ≤ M') : B.ball m c M ⊆ B.ball m d M' := by
  rintro _ ⟨x, h, rfl⟩
  exact ball_sum ((Bd.nonneg (h 0).2).trans g) fun a ha => ⟨l ha, (h a).1, Bd.mono (h a).2 g⟩

theorem ball_mul [DecidableEq C] {x y : B.F} (hx : x ∈ B.ball m c M) (hy : y ∈ B.ball m d M') :
    x * y ∈ B.ball m (Finset.image₂ (· * ·) c d) (M * M') := by
  obtain ⟨x, h, rfl⟩ := hx; obtain ⟨y, k, rfl⟩ := hy
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm, ← map_mul, ← Finset.sum_product']
  exact ball_sum (Bd.mul (h 0).2 (k 0).2).nonneg fun a ha => ⟨Finset.mem_image₂_of_mem (Finset.mem_product.1 ha).1 (Finset.mem_product.1 ha).2,
    ((gr (h _).1).mul (gr (k _).1)).conv, Bd.mul (h _).2 (k _).2⟩

section
variable {α : Type} {x y : α → B.F}

theorem null_of_ball (hc : ∀ a ∈ c, IsAlgebraic B.j.range a) {δ : α → ℝ} (t : Tendsto δ cofinite (𝓝 0))
    (h : ∀ a, x a ∈ B.ball m c (δ a)) : B.Null m x :=
  t.bddAbove_range_of_cofinite.elim fun M hM => ⟨⟨c, M, hc, Set.range_subset_iff.2 fun a => ball_mono le_rfl (hM ⟨a, rfl⟩) (h a)⟩,
    c, hc, fun _ e => (t.eventually_le_const e).mono fun a l => ball_mono le_rfl l (h a)⟩

theorem null_zero : B.Null m fun _ : α => 0 := null_of_ball (c := ∅) (by simp) tendsto_const_nhds fun _ => ball_zero le_rfl

theorem null_add (hx : B.Null m x) (hy : B.Null m y) : B.Null m fun a => x a + y a := by
  classical
  obtain ⟨⟨c, M, a, h⟩, d, b, k⟩ := hx; obtain ⟨⟨c', M', a', h'⟩, d', b', k'⟩ := hy
  exact ⟨⟨c ∪ c', max M M', Finset.forall_mem_union.2 ⟨a, a'⟩, Set.range_subset_iff.2 fun i =>
    ball_add (ball_mono Finset.subset_union_left le_sup_left (h ⟨i, rfl⟩)) (ball_mono Finset.subset_union_right le_sup_right (h' ⟨i, rfl⟩))⟩,
    d ∪ d', Finset.forall_mem_union.2 ⟨b, b'⟩, fun ε e => ((k ε e).and (k' ε e)).mono fun i h =>
    ball_add (ball_mono Finset.subset_union_left le_rfl h.1) (ball_mono Finset.subset_union_right le_rfl h.2)⟩

theorem null_mul_bounded {t : B.F} (ht : B.Bounded m {t}) (hx : B.Null m x) : B.Null m fun a => t * x a := by
  classical
  obtain ⟨e, r, f, ht⟩ := ht
  have ht := ball_mono le_rfl (le_max_left r 1) (ht rfl)
  obtain ⟨⟨c, M, a, h⟩, d, b, k⟩ := hx
  exact ⟨⟨_, _, Finset.forall_mem_image₂.2 fun x hx y hy => (f x hx).mul (a y hy), Set.range_subset_iff.2 fun i => ball_mul ht (h ⟨i, rfl⟩)⟩,
    _, Finset.forall_mem_image₂.2 fun x hx y hy => (f x hx).mul (b y hy), fun ε e => (k (ε / max r 1) (by positivity)).mono fun i h =>
    ball_mono le_rfl (mul_div_cancel₀ _ (by positivity)).le (ball_mul ht h)⟩

theorem null_mul {t : B.F} (ht : t ∈ Subring.closure {y | B.Bounded m {y}}) (hx : B.Null m x) : B.Null m fun a => t * x a := by
  induction ht using Subring.closure_induction generalizing x with
  | mem t h => exact null_mul_bounded h hx
  | zero => simpa using null_zero
  | one => simpa using hx
  | add _ _ _ _ a b => simpa only [add_mul] using null_add (a hx) (b hx)
  | mul _ _ _ _ a b => simpa only [mul_assoc] using a (b hx)
  | neg _ _ a =>
    simpa using null_mul_bounded (t := -1) ⟨{-1}, _, by simpa using isAlgebraic_one.neg,
      Set.singleton_subset_iff.2 ⟨_, fun _ => ⟨(ConvergentRingGraph.tch 1).conv, Bd.tch 1⟩, by simp⟩⟩ (a hx)
end

theorem exists_sum {ω : Type} {z : ω → WittVector p B.T} {a : ω → C} {b : ω → ℝ} (g : ∀ w, ConvergentRingGraph n (z w) (a w)) (h : ∀ w, Bd n (b w) (z w))
    (t : Tendsto b cofinite (𝓝 0)) (t' : Tendsto (fun w => B.wit (z w)) cofinite (𝓝 0)) (h0 : 0 ≤ M) (l : ∀ w, b w ≤ M) :
    ∃ Z, HasSum (fun w => B.wit (z w)) (B.wit Z) ∧ Bd n M Z ∧ B.Conv n Z ∧ HasSum a (B.ιW n Z) := by
  classical
  obtain ⟨S, hS⟩ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero t'
  obtain ⟨Z, rfl⟩ := (emb_boundary_witt B).isClosed.mem_of_tendsto hS (.of_forall fun s => ⟨_, map_sum _ _ s⟩)
  have key : ∀ ε, 0 ≤ ε → ∀ s : Finset ω, (∀ w ∉ s, b w ≤ ε) → Bd n ε (Z - ∑ w ∈ s, z w) := fun ε e s l => .of_approx fun k => by
    obtain ⟨u, d, su⟩ := ((Metric.tendsto_nhds.1 hS _ (pow_pos (q0 (p := p)) k)).and (eventually_ge_atTop s)).exists
    refine ⟨∑ w ∈ u \ s, z w, (emb_boundary_witt B).dvd_iff.2 ?_, .sum e fun w m => (h w).mono (l w (Finset.mem_sdiff.1 m).2)⟩
    rw [Finset.sum_sdiff_eq_sub su, sub_sub_sub_cancel_right, map_sub, map_sum, ← dist_eq_norm]; exact d.le
  refine ⟨Z, hS, by simpa using key M h0 ∅ fun w _ => l w, conv_of_lim (l := atTop) (fun s => ConvergentRingGraph.sum s g) fun ε e => ?_⟩
  have f := eventually_cofinite.1 (t.eventually_le_const e)
  exact (eventually_ge_atTop f.toFinset).mono fun s l => key ε e.le s fun w m => by_contra fun n => m (l (f.mem_toFinset.2 n))

theorem sum_bounded_overconvergent (R : B.Banach m) (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {ω α : Type}
    (deg : ω → ℕ) (hdeg : Tendsto deg cofinite atTop) {η Λ : ℝ} (h0 : 0 < η) (h1 : η < 1) (hΛ : 1 ≤ Λ)
    (y : ω → C) (hy : ∀ w, y w ∈ AdjoinedIntegerSubring B s ∧ ‖y w‖ ≤ η ^ deg w)
    (c : α → ω → R.R) (δ : α → ℝ) (hδ : Tendsto δ cofinite (𝓝 0)) (hc : ∀ a w, ‖c a w‖ ≤ δ a * Λ ^ deg w) :
    ∀ᶠ n in atTop, ∃ (x : α → B.F) (u : α → C), B.Null n x ∧ ∀ a, (x a, u a) ∈ B.graph n ∧
      HasSum (fun w => y w • B.wit (R.incl (c a w))) (x a) ∧ HasSum (fun w => y w * B.ιW n (R.incl (c a w))) (u a) := by
  classical
  have := B.ultraC
  obtain ⟨ι, _, e, o, alg, sp⟩ := exists_lattice hs
  choose v hv using fun w => sp _ (hy w).1
  have lv : ∀ w i, ‖B.j (v w i)‖ ≤ η ^ deg w := fun w i => (o.le (emb_boundary_j B) (v w) i).trans (hv w ▸ (hy w).2)
  obtain ⟨θ, l, θ1⟩ := exists_between h1
  have θ0 := h0.trans l
  filter_upwards [eventually_ge_atTop m, ev_pow_ge (p := p) ((one_lt_div h0).2 l) Λ] with n mn hn
  obtain ⟨r, r0, rp, rt⟩ : ∃ r : α → ℝ, (∀ a, 0 ≤ r a) ∧ (∀ a, r a ^ p ^ n = |δ a|) ∧ Tendsto r cofinite (𝓝 0) :=
    ⟨_, fun a => by positivity, fun a => Real.rpow_inv_natCast_pow (abs_nonneg _) (NeZero.ne _),
      Tendsto.rpow_const_nhds_zero (by simpa using hδ.abs) (B.teich n).e_pos⟩
  have b : ∀ a i w, Bd n (r a * θ ^ deg w) (WittVector.map B.jT (v w i) * R.incl (c a w)) := fun a i w => by
    have := r0 a
    refine (((bd_j _).mono (lv w i)).mul (bd_of_pow (M := r a * (θ / η) ^ deg w) mn (R.term_le _) (by positivity) ((hc a w).trans ?_))).mono ?_
    · rw [mul_pow, rp, pow_right_comm]; gcongr; exact le_abs_self _
    · rw [mul_left_comm, ← mul_pow, mul_div_cancel₀ _ h0.ne']
  choose Z sw bd cv sι using fun a i => exists_sum (fun w => (gr_j (v w i)).mul (gr (conv_mono mn (R.conv (c a w))))) (b a i)
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ0.le θ1).comp hdeg).const_mul (r a))
    (squeeze_zero_norm (fun w => by rw [map_mul, B.witt_map_eq_algebraMap]; exact nmul' ((norm_algebraMap' _ _).trans_le (lv w i)) (B.norm_witt_le_one _))
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp hdeg)) (r0 a) fun w => mul_le_of_le_one_right (r0 a) (pow_le_one₀ θ0.le θ1.le)
  refine ⟨fun a => ∑ i, e i • B.wit (Z a i), fun a => ∑ i, e i * B.ιW n (Z a i), null_of_ball (c := Finset.univ.image e) (by simpa using alg) rt
    fun a => ball_sum (r0 a) fun i _ => ⟨by simp, cv a i, bd a i⟩, fun a => ⟨?_, ?_, ?_⟩⟩
  · simpa only [Algebra.smul_def] using sum_mem_graph .univ e fun i => (gr (cv a i)).mem
  · refine (hasSum_sum fun i _ => (sw a i).const_smul (e i)).congr_fun fun w => ?_
    simp only [← hv, comb_apply, Finset.sum_smul, map_mul, B.witt_map_eq_algebraMap, mul_smul, ← Algebra.smul_def]
  · refine (hasSum_sum fun i _ => (sι a i).mul_left (e i)).congr_fun fun w => ?_
    simp only [← hv, comb_apply, Finset.sum_mul, mul_assoc]

end ArtinSoluble.P.Bdry
