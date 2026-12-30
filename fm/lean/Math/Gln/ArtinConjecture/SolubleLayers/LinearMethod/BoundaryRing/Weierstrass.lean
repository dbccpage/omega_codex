import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Laurent
import Gln.ArtinConjecture.SolubleLayers.Algebra.TateAlgebras.WeierstrassPreparation
open Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace ArtinSoluble.L.Laurent

abbrev nontrivial (k C : Type) [NontriviallyNormedField k] [NormedField C] [NormedAlgebra k C] : NontriviallyNormedField C where
  non_trivial := let ⟨x, h⟩ := NormedField.exists_one_lt_norm k; ⟨algebraMap k C x, by simpa⟩

variable {C : Type} [NontriviallyNormedField C] {s r : Cˣ} {f g P : C → C} {x y : C}

variable (s r) in
def ann : Set C := {x | ‖(s : C)‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖(r : C)‖}

variable (s r) in
abbrev IsHolomorphicOnAnnulus (f : C → C) : Prop := UnifLim (laurentMonomials C) (ann s r) f

theorem ann_ne (h : x ∈ ann s r) : x ≠ 0 := norm_pos_iff.1 (s.norm_pos.trans_le h.1)
theorem ann_bdd : UnifLim.Bdd (laurentMonomials C) (ann s r) := bdd_laurentMonomials s.norm_pos fun _ h => h
theorem ann_round : Round (ann s r) := round fun t => _ ≤ t ∧ t ≤ _
theorem isHolomorphicOnAnnulus_id : IsHolomorphicOnAnnulus s r fun x => x := by simpa using unif_zpow (U := ann s r) 1
theorem isHolomorphicOnAnnulus_inv : IsHolomorphicOnAnnulus s r fun x => x⁻¹ := by simpa using unif_zpow (U := ann s r) (-1)

theorem exists_ann (hx : x ≠ 0) (s r : Cˣ) : ∃ s' r', x ∈ ann s' r' ∧ ann s r ⊆ ann s' r' := by
  obtain ⟨a, a0, ha⟩ := NormedField.exists_norm_lt C (lt_min (norm_pos_iff.2 hx) s.norm_pos)
  obtain ⟨b, hb⟩ := NormedField.exists_lt_norm C (max ‖x‖ ‖(r : C)‖)
  rw [lt_min_iff] at ha; rw [max_lt_iff] at hb
  exact ⟨.mk0 a (norm_pos_iff.1 a0), .mk0 b (norm_pos_iff.1 (r.norm_pos.trans hb.2)), ⟨ha.1.le, hb.1.le⟩,
    fun y h => ⟨ha.2.le.trans h.1, h.2.trans hb.2.le⟩⟩

theorem comb_eq (h : IsComb (laurentMonomials C) f) : ∃ (Q : Polynomial C) (n : ℕ), ∀ x ≠ 0, f x = Q.eval x / x ^ n := by
  induction h with
  | single h v =>
    obtain ⟨m, h⟩ := h
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    exacts [⟨.C v * .X ^ n, 0, fun x k => by simpa [h x k] using mul_comm _ _⟩, ⟨.C v, n, fun x k => by simp [h x k, inv_mul_eq_div]⟩]
  | add _ _ a b =>
    obtain ⟨⟨P, m, a⟩, Q, n, b⟩ := And.intro a b
    exact ⟨P * .X ^ n + .X ^ m * Q, m + n, fun x k => by simp [a x k, b x k, div_add_div, k, pow_add]⟩

variable [IsUltrametricDist C]

theorem circle_nhds (h : x ≠ 0) : ∀ᶠ y in 𝓝 x, ‖y‖ = ‖x‖ := (eventually_norm_sub_lt x (norm_pos_iff.2 h)).mono fun _ => eq_of_lt

theorem ann_nhds (h : x ∈ ann s r) : ann s r ∈ 𝓝 x := (circle_nhds (ann_ne h)).mono (ann_round x h)

theorem IsHolomorphicOnAnnulus.continuousAt (hf : IsHolomorphicOnAnnulus s r f) (h : x ∈ ann s r) : ContinuousAt f x := by
  refine (continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_).continuousAt (ann_nhds h)
  obtain ⟨ε, hε, hu⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 hu
  obtain ⟨g, hg, k⟩ := hf ε hε
  obtain ⟨Q, n, e⟩ := comb_eq hg
  exact ⟨g, (Q.continuousOn.div (continuousOn_pow n) fun x h => pow_ne_zero _ (ann_ne h)).congr fun x h => e x (ann_ne h),
    fun x h => hu (by simpa [dist_eq_norm] using k x h)⟩

theorem punctured {Q : C → Prop} (h : ∀ᶠ y in cofinite, y ∈ ann s r → Q y) (hx : x ∈ ann s r) : ∀ᶠ y in 𝓝[≠] x, Q y :=
  Eventually.mp (mem_nhdsWithin_of_mem_nhds (ann_nhds hx)) (h.filter_mono (nhdsNE_le_cofinite x))

omit [IsUltrametricDist C] in
theorem eq_of_punctured (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝[≠] x, f y = g y) : f x = g x :=
  tendsto_nhds_unique_of_frequently_eq hf hg (h.frequently.filter_mono nhdsWithin_le_nhds)

variable [CompleteSpace C] [IsAlgClosed C]

theorem IsHolomorphicOnAnnulus.series (hf : IsHolomorphicOnAnnulus s r f) : ∃ a : ℤ → C, ∀ x ∈ ann s r, HasSum (fun m => a m * x ^ m) (f x) :=
  ann_round.exists_laurent (fun h => ann_ne h rfl) hf

theorem IsHolomorphicOnAnnulus.eq_zero (hf : IsHolomorphicOnAnnulus s r f) (hx : x ∈ ann s r) (h : ∀ᶠ y in 𝓝 x, f y = 0) (hy : y ∈ ann s r) : f y = 0 := by
  obtain ⟨a, ha⟩ := hf.series
  obtain rfl : a = 0 := strassmann_circle (norm_pos_iff.2 (ann_ne hx)) (infinite_of_mem_nhds x
    (by filter_upwards [h, circle_nhds (ann_ne hx)] with y h k using ⟨k, h ▸ ha y (ann_round x hx y k)⟩))
  simpa using (ha y hy).tsum_eq.symm

variable (s r) in
def co (i : Fin 2) (x : C) : C := ![(r : C)⁻¹ * x, s * x⁻¹] i

omit [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] in
theorem isHolomorphicOnAnnulus_co : ∀ i, IsHolomorphicOnAnnulus s r (co s r i) :=
  Fin.forall_fin_two.2 ⟨(UnifLim.const (r : C)⁻¹).mul ann_bdd isHolomorphicOnAnnulus_id, (UnifLim.const (s : C)).mul ann_bdd isHolomorphicOnAnnulus_inv⟩

omit [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] in
theorem co_le (h : x ≠ 0) : (∀ i, ‖co s r i x‖ ≤ 1) ↔ x ∈ ann s r := by
  simp [co, ann, inv_mul_le_iff₀ r.norm_pos, mul_inv_le_iff₀ (norm_pos_iff.2 h), and_comm]

theorem IsHolomorphicOnAnnulus.series_co (hf : IsHolomorphicOnAnnulus s r f) : ∃ (b : ℤ → C) (i : ℤ → Fin 2) (n : ℤ → ℕ), (∀ ε : ℝ, 0 < ε → ∀ᶠ m in cofinite, ‖b m‖ ≤ ε) ∧
    ∀ x ∈ ann s r, HasSum (fun m => b m * co s r (i m) x ^ n m) (f x) := by
  obtain e | ⟨x, hx⟩ := (ann s r).eq_empty_or_nonempty
  · exact ⟨0, 0, 0, fun _ h => by simp [h.le], by simp [e]⟩
  obtain ⟨a, ha⟩ := hf.series
  have key (m : ℤ) : ∃ (t : Cˣ) (i : Fin 2) (n : ℕ), (t = s ∨ t = r) ∧ ∀ x, (t : C) ^ m * co s r i x ^ n = x ^ m := by
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    exacts [⟨r, 0, n, by simp [co, mul_pow]⟩, ⟨s, 1, n, by simp [co, mul_pow]⟩]
  choose t i n ht e using key
  refine ⟨fun m => a m * (t m : C) ^ m, i, n, fun ε hε => ?_, by simpa only [mul_assoc, e]⟩
  filter_upwards [small (ha s ⟨le_rfl, hx.1.trans hx.2⟩) hε, small (ha r ⟨hx.1.trans hx.2, le_rfl⟩) hε] with m _ _
  obtain h | h := ht m <;> rwa [h]

theorem IsHolomorphicOnAnnulus.exists_div (hf : IsHolomorphicOnAnnulus s r f) (hy : y ∈ ann s r) : ∃ q, IsHolomorphicOnAnnulus s r q ∧ ∀ x ∈ ann s r, f x - f y = (x - y) * q x := by
  have one : ∀ i, ∃ q, IsHolomorphicOnAnnulus s r q ∧ ∀ x ∈ ann s r, co s r i x - co s r i y = (x - y) * q x := Fin.forall_fin_two.2
    ⟨⟨_, .const (r : C)⁻¹, fun x _ => by simp [co]; ring⟩, _, isHolomorphicOnAnnulus_inv.mul ann_bdd (.const (-s / y)), fun x hx => by
      have := ann_ne hx; have := ann_ne hy; simp [co]; field_simp; ring⟩
  choose q q1 q2 using one
  obtain ⟨B, hB⟩ := (UnifLim.pi (f := fun x i => q i x) q1).bdd ann_bdd
  obtain ⟨b, i, n, hb, h⟩ := hf.series_co
  let F (m : ℤ) (x : C) := q (i m) x * b m * ∑ k ∈ .range (n m), co s r (i m) x ^ k * co s r (i m) y ^ (n m - 1 - k)
  have pw {x} (h : x ∈ ann s r) (i) (k : ℕ) : ‖co s r i x ^ k‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((co_le (ann_ne h)).2 h i)
  have hF (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in cofinite, ∀ x ∈ ann s r, ‖F m x‖ ≤ ε := by
    obtain ⟨d, d0, hd⟩ := exists_pos_mul_lt hε B
    exact (hb d d0).mono fun m h x hx => (norm_mul_le_of_le (norm_mul_le_of_le ((norm_le_pi_norm (q · x) (i m)).trans (hB x hx)) h)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by simp) fun k _ => norm_mul_le_of_le (pw hx _ _) (pw hy _ _))).trans (by linarith)
  refine ⟨_, .tsum (F := F) (fun m => ((q1 _).mul ann_bdd (.const _)).mul ann_bdd
    (.sum _ fun k _ => ((isHolomorphicOnAnnulus_co _).pow ann_bdd k).mul ann_bdd (.const _))) hF, fun x hx => ?_⟩
  refine ((h x hx).sub (h y hy)).unique (((summable fun ε hε => (hF ε hε).mono fun _ h => h x hx).hasSum.mul_left _).congr_fun fun m => ?_)
  rw [← mul_sub, ← geom_sum₂_mul, q2 _ x hx]; simp only [F]; ring

variable (s r) in
theorem exists_ring : ∃ (A : Type) (_ : CommRing A) (φ : A →+* ann s r → C), IsNoetherianRing A ∧
    (∀ a, ∃ f, IsHolomorphicOnAnnulus s r f ∧ ∀ x, φ a x = f x) ∧ (∀ f, IsHolomorphicOnAnnulus s r f → ∃ a, ∀ x, φ a x = f x) ∧
    ∀ I : Ideal A, (∀ x, ∃ a ∈ I, φ a x ≠ 0) → ∃ a ∈ I, ∀ x, φ a x = 1 := by
  classical
  let Z := {t : Fin 2 → C // ∀ i, ‖t i‖ ≤ 1}
  obtain ⟨A, _, _, _, e, X, h, hX⟩ : ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra C A) (_ : CompleteSpace A)
      (e : Z → A →ₐ[C] C) (X : Fin 2 → A), TateAlg.Gen e X ∧ ∀ t i, e t (X i) = t.1 i := by
    have : Nonempty Z := ⟨0, by simp⟩
    obtain ⟨R, X, c, hX, d⟩ := TateAlg.exists_closure (K := C) (A := Z →ᵇ C) fun i : Fin 2 =>
      .ofNormedAddCommGroup (·.1 i) ((continuous_apply i).comp continuous_subtype_val) 1 (·.2 i)
    let e (t : Z) : R →ₐ[C] C := ⟨⟨⟨⟨(·.1 t), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => by simp⟩
    have k (t i) : e t (X i) = t.1 i := congr($(hX i) t)
    exact ⟨R, inferInstance, inferInstance, c, e, X, ⟨fun {f _} => BoundedContinuousFunction.norm_le_of_nonempty (f := f.1),
      fun t i => TateAlg.mem_O.2 (k t i ▸ t.2 i), fun t => ⟨⟨(t ·), fun i => TateAlg.mem_O.1 (t i).2⟩, k _⟩, d⟩, k⟩
  let j (x : ann s r) : Z := ⟨(co s r · x), (co_le (ann_ne x.2)).2 x.2⟩
  refine ⟨A, inferInstance, RingHom.pi fun x => (e (j x)).toRingHom, h.good.noetherian, fun a => ?_, fun f hf => ?_, fun I hI => ?_⟩
  · refine ⟨fun x => if k : x ∈ ann s r then e (j ⟨x, k⟩) a else 0, .of_approx 1 fun ε hε => ?_, by simp⟩
    obtain ⟨Q, hQ⟩ := h.dense.exists_dist_lt a hε
    refine ⟨fun x => Q.eval (co s r · x), ?_, fun x k => ?_⟩
    · clear hQ
      induction Q using MvPolynomial.induction_on with
      | C c => simpa using UnifLim.const c
      | add _ _ a b => simpa using a.add b
      | mul_X _ i a => simpa using a.mul ann_bdd (isHolomorphicOnAnnulus_co i)
    · rw [dist_eq_norm] at hQ
      simpa [k, MvPolynomial.comp_aeval_apply, hX] using (h.le (j ⟨x, k⟩) _).trans hQ.le
  · obtain ⟨b, i, n, hb, k⟩ := hf.series_co
    have := h.ultra
    obtain ⟨a, ha⟩ : Summable fun m => b m • X (i m) ^ n m := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (hb ε hε).mono fun m k => mem_closedBall_zero_iff.2 (h.sup.2 fun t => by
        simpa [hX] using (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (n := n m) (norm_nonneg _) (t.2 (i m)))).trans k))
    exact ⟨a, fun x => (ha.map (e (j x)) (map_continuous _)).unique ((k x x.2).congr_fun fun m => by simp [hX, j])⟩
  suffices k : Ideal.span {X 0 * X 1 - algebraMap C A (s / r)} ⊔ I = ⊤ by
    obtain ⟨u, a, ha, k⟩ := Ideal.mem_span_singleton_sup.1 ((Ideal.eq_top_iff_one _).1 k)
    refine ⟨a, ha, fun x => ?_⟩
    have := ann_ne x.2
    have : co s r 0 x * co s r 1 x = s / r := by simp [co]; field_simp
    simpa [hX, j, this] using congrArg (e (j x)) k
  by_contra k
  obtain ⟨t, ht⟩ := h.good.exists_point k
  have k : t.1 0 * t.1 1 = s / r := by simpa [hX, sub_eq_zero] using ht _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have t0 : t.1 0 ≠ 0 := left_ne_zero_of_mul (k.trans_ne (by simp))
  have c : ∀ i, co s r i (r * t.1 0) = t.1 i := by simp [co]; field_simp at k ⊢; linear_combination -k
  let x : ann s r := ⟨_, (co_le (mul_ne_zero r.ne_zero t0)).1 fun i => c i ▸ t.2 i⟩
  obtain ⟨a, ha, ne⟩ := hI x
  exact ne ((congrArg (e · a) (show j x = t from Subtype.ext (funext c))).trans (ht a (Ideal.mem_sup_right ha)))

theorem IsHolomorphicOnAnnulus.inv (hf : IsHolomorphicOnAnnulus s r f) (h : ∀ x ∈ ann s r, f x ≠ 0) : IsHolomorphicOnAnnulus s r fun x => (f x)⁻¹ := by
  obtain ⟨A, _, φ, -, h1, h2, h3⟩ := exists_ring s r
  obtain ⟨a, ha⟩ := h2 f hf
  obtain ⟨_, m, e⟩ := h3 (.span {a}) fun x => ⟨a, Ideal.mem_span_singleton_self a, ha x ▸ h x x.2⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 m
  obtain ⟨g, hg, hb⟩ := h1 b
  exact hg.congr fun x hx => eq_inv_of_mul_eq_one_left (by simpa [ha, hb] using e ⟨x, hx⟩)

theorem IsHolomorphicOnAnnulus.prepare (hf : IsHolomorphicOnAnnulus s r f) (hy : y ∈ ann s r) (ne : f y ≠ 0) : ∃ (Z : Multiset C) (u : C → C), (∀ z ∈ Z, z ∈ ann s r) ∧
    IsHolomorphicOnAnnulus s r u ∧ ∀ x ∈ ann s r, u x ≠ 0 ∧ f x = (Z.map (x - ·)).prod * u x := by
  obtain ⟨A, _, φ, _, h1, h2, -⟩ := exists_ring s r
  obtain ⟨a, ha⟩ := h2 f hf
  induction a using (InvImage.wf (fun a : A => Ideal.span {a} ⊔ RingHom.ker φ) wellFounded_gt).induction generalizing f with | _ a ih
  by_cases! h : ∀ x ∈ ann s r, f x ≠ 0
  · exact ⟨0, f, by simp, hf, by simpa⟩
  obtain ⟨z, hz, z0⟩ := h
  obtain ⟨q, hq, e⟩ := hf.exists_div hz
  simp only [z0, sub_zero] at e
  replace ne := right_ne_zero_of_mul (e y hy ▸ ne)
  obtain ⟨⟨b, hb⟩, c, hc⟩ := And.intro (h2 q hq) (h2 _ (isHolomorphicOnAnnulus_id.sub (.const z)))
  suffices k : Ideal.span {a} ⊔ RingHom.ker φ < Ideal.span {b} ⊔ RingHom.ker φ by
    obtain ⟨Z, u, hZ, hu, k⟩ := ih b k hq ne hb
    exact ⟨z ::ₘ Z, u, by simpa [hz], hu, fun x hx => ⟨(k x hx).1, by simp [e x hx, (k x hx).2, mul_assoc]⟩⟩
  simp only [lt_iff_le_not_ge, sup_le_iff, le_sup_right, and_true, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_sup, RingHom.mem_ker]
  refine ⟨⟨c, a - c * b, funext fun x => by simp [ha, hb, hc, e x x.2], by ring⟩, fun ⟨d, n, hn, k⟩ => ne (hq.eq_zero hz ?_ hy)⟩
  obtain ⟨g, hg, hd⟩ := h1 d
  filter_upwards [ann_nhds hz, ((hg.continuousAt hz).tendsto.mul (tendsto_id.sub_const z)).eventually_ne (b₂ := 1) (by simp)] with x hx ne
  exact eq_zero_of_mul_eq_self_left ne (by simpa [hn, ha, hb, hd, e x hx, mul_assoc] using congr(φ $k ⟨x, hx⟩))

theorem IsHolomorphicOnAnnulus.exists_dominant (hf : IsHolomorphicOnAnnulus s r f) (h : ∀ x ∈ ann s r, f x ≠ 0) : ∃ (c : C) (j : ℤ), ∀ x ∈ ann s r, ‖f x / (c * x ^ j) - 1‖ < 1 := by
  let D (f : C → C) := ∃ (c : C) (j : ℤ), ∀ x ∈ ann s r, ‖f x / (c * x ^ j) - 1‖ < 1
  have mul {f g k : C → C} (a : D f) (b : D g) (e : ∀ x ∈ ann s r, k x = f x * g x) : D k := by
    obtain ⟨⟨c, i, a⟩, d, j, b⟩ := And.intro a b
    refine ⟨c * d, i + j, fun x hx => ?_⟩
    rw [e x hx, zpow_add₀ (ann_ne hx), mul_mul_mul_comm, ← div_mul_div_comm, show ∀ u v : C, u * v - 1 = u * (v - 1) + (u - 1) by intros; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (a x hx))
    rw [norm_mul, eq_of_lt ((a x hx).trans_eq norm_one.symm), norm_one, one_mul]; exact b x hx
  obtain ⟨B, hB⟩ := (hf.inv h).bdd ann_bdd
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt one_pos B
  obtain ⟨g, hg, k⟩ := hf ε hε
  obtain ⟨Q, n, e⟩ := comb_eq hg
  have key (x) (hx : x ∈ ann s r) : ‖f x - g x‖ < ‖g x‖ := by
    have := (norm_mul_le_of_le (hB x hx) (k x hx)).trans_lt lt
    rw [norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 (h x hx))] at this
    rwa [eq_of_lt (a := g x) (b := f x) (by rwa [norm_sub_rev])]
  have g0 (x hx) := norm_pos_iff.1 ((norm_nonneg _).trans_lt (key x hx))
  have Q0 (x) (hx : x ∈ ann s r) : Q.eval x ≠ 0 := fun h => g0 x hx (by simp [e x (ann_ne hx), h])
  refine mul (f := fun x => f x / g x) (g := g) ⟨1, 0, fun x hx => by
    simpa [div_sub_one (g0 x hx), div_lt_one (norm_pos_iff.2 (g0 x hx))] using key x hx⟩ ?_ fun x hx => by simp [g0 x hx]
  refine mul (f := fun x => Q.leadingCoeff * x ^ (-n : ℤ)) (g := fun x => (Q.roots.map (x - ·)).prod) ⟨Q.leadingCoeff, -n, fun x hx => ?_⟩ ?_
    fun x hx => by rw [e x (ann_ne hx), (IsAlgClosed.splits Q).eval_eq_prod_roots]; simp; ring
  · have : Q ≠ 0 := fun h => Q0 x hx (by simp [h])
    simp [this, ann_ne hx]
  have : ∀ z ∈ Q.roots, z ∉ ann s r := fun z h k => Q0 z k (Polynomial.isRoot_of_mem_roots h)
  generalize Q.roots = Z at this
  induction Z using Multiset.induction with
  | empty => exact ⟨1, 0, by simp⟩
  | cons z Z ih =>
    refine mul (f := (· - z)) ?_ (ih fun _ h => this _ (by simp [h])) (by simp)
    obtain h | h := (not_and_or.1 (this z (by simp))).imp not_le.1 not_le.1
    · exact ⟨1, 1, fun x hx => by simpa [div_sub_one (ann_ne hx), div_lt_one (norm_pos_iff.2 (ann_ne hx))] using h.trans_le hx.1⟩
    · have z0 := r.norm_pos.trans h
      exact ⟨-z, 0, fun x hx => by simpa [div_sub_one, norm_pos_iff.1 z0, div_lt_one z0] using hx.2.trans_lt h⟩

variable (s r) in
def Mero (P : C → C) : Prop := ∃ g f, IsHolomorphicOnAnnulus s r g ∧ IsHolomorphicOnAnnulus s r f ∧ ∀ᶠ x in cofinite, x ∈ ann s r → g x ≠ 0 ∧ P x = f x / g x

theorem IsHolomorphicOnAnnulus.finite_zeros (hf : IsHolomorphicOnAnnulus s r f) (hy : y ∈ ann s r) (ne : f y ≠ 0) : ∀ᶠ x in cofinite, x ∈ ann s r → f x ≠ 0 := by
  obtain ⟨Z, u, -, -, h⟩ := hf.prepare hy ne
  exact Z.finite_toSet.eventually_cofinite_notMem.mono fun x k hx => by simpa [h x hx, sub_eq_zero] using k

theorem Mero.an (h : Mero s r P) (c : ∀ x ∈ ann s r, ContinuousAt P x) : IsHolomorphicOnAnnulus s r P := by
  obtain e | ⟨x, hx⟩ := (ann s r).eq_empty_or_nonempty
  · exact isHolomorphicOnAnnulus_id.congr (by simp [e])
  obtain ⟨g, f, hg, hf, h⟩ := h
  obtain ⟨y, hy, ne⟩ := (punctured (h.mono fun _ h k => And.intro k (h k).1) hx).exists
  obtain ⟨Z, u, hZ, hu, k⟩ := hg.prepare hy ne
  obtain ⟨v, hv, e⟩ : ∃ v, IsHolomorphicOnAnnulus s r v ∧ ∀ᶠ x in cofinite, x ∈ ann s r → (Z.map (x - ·)).prod * P x = v x :=
    ⟨_, hf.mul ann_bdd (hu.inv fun x h => (k x h).1), h.mono fun x h hx => by
      have := left_ne_zero_of_mul ((k x hx).2 ▸ (h hx).1)
      rw [(h hx).2, (k x hx).2]; field_simp⟩
  clear k
  induction Z using Multiset.induction generalizing v with
  | empty => exact hv.congr fun x hx => (eq_of_punctured (c x hx) (hv.continuousAt hx) (by simpa using punctured e hx)).symm
  | cons z Z ih =>
    obtain ⟨hz, hZ⟩ := Multiset.forall_mem_cons.1 hZ
    have := eq_of_punctured ((continuous_multiset_prod (z ::ₘ Z) fun a _ => continuous_sub_right a).continuousAt.mul (c z hz))
      (hv.continuousAt hz) (punctured e hz)
    obtain ⟨q, hq, k⟩ := hv.exists_div hz
    exact ih hZ q hq ((e.and (eventually_cofinite_ne z)).mono fun x h hx => by
      simpa [← this, ← h.1 hx, mul_assoc, sub_eq_zero, h.2] using k x hx)

theorem Mero.exists_order (h : Mero s r P) (hx : x ∈ ann s r) (ne : ∀ᶠ y in cofinite, P y ≠ 0) :
    ∃ (k : ℤ) (c : C), c ≠ 0 ∧ Tendsto (fun y => P y / (y - x) ^ k) (𝓝[≠] x) (𝓝 c) := by
  classical
  obtain ⟨g, f, hg, hf, h⟩ := h
  obtain ⟨y, hy, f0, g0⟩ := (punctured ((h.and ne).mono fun _ h k => And.intro k (div_ne_zero_iff.1 ((h.1 k).2 ▸ h.2))) hx).exists
  have key {f} (hf : IsHolomorphicOnAnnulus s r f) (ne : f y ≠ 0) : ∃ (n : ℕ) (u : C → C), ContinuousAt u x ∧ u x ≠ 0 ∧ ∀ y ∈ ann s r, f y = (y - x) ^ n * u y := by
    obtain ⟨Z, u, -, hu, k⟩ := hf.prepare hy ne
    refine ⟨Z.count x, _, (continuous_multiset_prod (Z.filter (¬ · = x)) fun a _ => continuous_sub_right a).continuousAt.mul
      (hu.continuousAt hx), by simp [k x hx, sub_eq_zero], fun y hy => ?_⟩
    conv_lhs => rw [(k y hy).2, ← Z.filter_add_not (· = x), show Z.filter (· = x) = .replicate (Z.count x) x by convert Z.filter_eq' x]
    simp [mul_assoc]
  obtain ⟨⟨m, u, u1, u0, hu⟩, n, v, v1, v0, hv⟩ := And.intro (key hf f0) (key hg g0)
  refine ⟨m - n, _, div_ne_zero u0 v0, ((u1.div v1 v0).mono_left nhdsWithin_le_nhds).congr'
    (punctured ((h.and (eventually_cofinite_ne x)).mono fun y h k => ?_) hx)⟩
  have := sub_ne_zero.2 h.2
  simp only [Pi.div_apply, (h.1 k).2, hu y k, hv y k, zpow_sub₀ this, zpow_natCast]; field_simp

theorem exists_entire (h : ∀ s r, IsHolomorphicOnAnnulus s r f) : ∃ a : ℤ → C, ∀ x ≠ 0, HasSum (fun m => a m * x ^ m) (f x) := by
  choose a ha using fun s r => (h s r).series
  refine ⟨a 1 1, fun x hx => ?_⟩
  obtain ⟨s, r, hx, k⟩ := exists_ann hx 1 1
  rw [ann_round.rot.unique (fun m => ⟨1, by simp [ann]⟩) (ha 1 1) fun y h => ha s r y (k h)]
  exact ha s r x hx

theorem liouville (h : ∀ s r, IsHolomorphicOnAnnulus s r f) {M : ℝ} (k : ∀ x ≠ 0, ‖f x‖ ≤ M) (hx : x ≠ 0) : f x = f 1 := by
  obtain ⟨a, ha⟩ := exists_entire h
  suffices z : ∀ m ≠ 0, a m = 0 from (ha x hx).unique ((ha 1 one_ne_zero).congr_fun fun m => by by_cases h : m = 0 <;> simp [h, z])
  intro m hm
  by_contra ne
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm C
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ‖a m‖) (one_lt_zpow₀ ht (mul_self_pos.2 hm))
  have := (round (0 < ·)).rot.cauchy (fun x h => ha x (norm_pos_iff.1 h)) (fun x h => k x (norm_pos_iff.1 h)) m (x := t ^ (m * n))
    (show 0 < ‖_‖ by rw [norm_zpow]; positivity)
  rw [← zpow_mul, mul_right_comm, norm_mul, norm_zpow, zpow_mul, zpow_natCast] at this
  exact this.not_gt ((div_lt_iff₀' (norm_pos_iff.2 ne)).1 hn)

theorem exists_monomial (h : ∀ s r, IsHolomorphicOnAnnulus s r f) (k : ∀ x ≠ 0, f x ≠ 0) : ∃ j : ℤ, ∀ x ≠ 0, f x = f 1 * x ^ j := by
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm C
  lift t to Cˣ using (norm_pos_iff.1 (one_pos.trans ht)).isUnit
  choose c j e using fun s r => (h s r).exists_dominant fun x h => k x (ann_ne h)
  replace e {s r x} (hx : x ∈ ann s r) : ‖f x‖ = ‖c s r‖ * ‖x‖ ^ j s r :=
    eq_of_div_eq_one (by simpa using eq_of_lt ((e s r x hx).trans_eq norm_one.symm))
  replace e {s r x} (h1 : 1 ∈ ann s r) (hx : x ∈ ann s r) : ‖f x‖ = ‖f 1‖ * ‖x‖ ^ j s r := by simp [e hx, e h1]
  obtain ⟨m1, mt⟩ : 1 ∈ ann 1 t ∧ (t : C) ∈ ann 1 t := by simp [ann, ht.le]
  refine ⟨j 1 t, fun x hx => ?_⟩
  have := liouville (fun s r => (h s r).mul ann_bdd (unif_zpow (-j 1 t))) (M := ‖f 1‖) (fun x x0 => ?_) hx
  · simpa [mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ hx)] using this
  obtain ⟨s, r, hx, l⟩ := exists_ann x0 1 t
  have : j s r = j 1 t := (zpow_right_strictMono₀ ht).injective
    (mul_left_cancel₀ (norm_ne_zero_iff.2 (k 1 one_ne_zero)) ((e (l m1) (l mt)).symm.trans (e m1 mt)))
  simp [e (l m1) hx, this, zpow_ne_zero _ (norm_ne_zero_iff.2 x0)]

theorem exists_rational (h : ∀ s r, Mero s r P) {Z : Finset C} (h0 : 0 ∉ Z) (k : ∀ x ≠ 0, x ∉ Z → ContinuousAt P x ∧ P x ≠ 0) :
    ∃ (c : C) (j : ℤ) (n : C → ℤ), c ≠ 0 ∧ ∀ x ≠ 0, x ∉ Z → P x = c * x ^ j * ∏ z ∈ Z, (x - z) ^ n z := by
  classical
  induction Z using Finset.induction generalizing P with
  | empty =>
    simp only [Finset.notMem_empty, not_false_eq_true, forall_const] at k
    obtain ⟨j, e⟩ := exists_monomial (fun s r => (h s r).an fun x h => (k x (ann_ne h)).1) fun x h => (k x h).2
    exact ⟨P 1, j, 0, (k 1 one_ne_zero).2, fun x h _ => by simp [e x h]⟩
  | insert z Z hz ih =>
    obtain ⟨s, r, m, -⟩ := exists_ann (ne_of_mem_of_not_mem (Z.mem_insert_self z) h0) 1 1
    obtain ⟨l, v, v0, hv⟩ := (h s r).exists_order m (((eventually_cofinite_ne 0).and (insert z Z).eventually_cofinite_notMem).mono
      fun x h => (k x h.1 h.2).2)
    simp only [Finset.mem_insert, not_or] at h0 k ⊢
    have := ih (P := Function.update (fun y => P y / (y - z) ^ l) z v) (fun s r => ?_) h0.2 fun x x0 hx => ?_
    · obtain ⟨c, j, n, c0, e⟩ := this
      refine ⟨c, j, fun y => if y ∈ Z then n y else l, c0, fun x x0 hx => ?_⟩
      have := e x x0 hx.2
      rw [Function.update_of_ne hx.1, div_eq_iff (zpow_ne_zero _ (sub_ne_zero.2 hx.1))] at this
      simp +contextual only [Finset.prod_insert hz, hz, if_true, if_false, this]; ring
    · obtain ⟨g, f, hg, hf, h⟩ := h s r
      obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, l = a - b := ⟨l.toNat, (-l).toNat, by omega⟩
      refine ⟨_, _, hg.mul ann_bdd ((isHolomorphicOnAnnulus_id.sub (.const z)).pow ann_bdd a), hf.mul ann_bdd ((isHolomorphicOnAnnulus_id.sub (.const z)).pow ann_bdd b),
        (h.and (eventually_cofinite_ne z)).mono fun x h hx => ?_⟩
      have := sub_ne_zero.2 h.2
      simp [h.1 hx, h.2, this, zpow_sub₀ this, div_div_div_eq]
    obtain rfl | ne := eq_or_ne x z
    · exact ⟨continuousAt_update_same.2 hv, by simpa⟩
    have := sub_ne_zero.2 ne
    rw [continuousAt_update_of_ne ne, Function.update_of_ne ne]
    exact (k x x0 ⟨ne, hx⟩).imp (·.div ((continuous_sub_right z).continuousAt.zpow₀ l (.inl this)) (zpow_ne_zero _ this))
      (div_ne_zero · (zpow_ne_zero _ this))

end ArtinSoluble.L.Laurent
