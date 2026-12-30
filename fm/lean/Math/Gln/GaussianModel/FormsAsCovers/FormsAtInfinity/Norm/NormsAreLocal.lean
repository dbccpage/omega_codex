import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.LocalPolynomialNorm

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Sheaves Filter Topology
open MvPolynomial (X)

variable {P J : Type} {Y : Space P}

def series (T : Sheaves P) (ζ : J → Poly P) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ := ∑' j, T.op (ζ j) χ M

theorem isTest_tsum {T : Sheaves P} {Q} {c : J → ℝ} {t : J → T.Ob → ℝ} (s : Summable c) (h : ∀ j, T.IsTest Q (c j) (t j)) :
    (∀ M, Q M → Summable (t · M)) ∧ T.IsTest Q (∑' j, c j) fun M => ∑' j, t j M :=
  have k (M) (m : Q M) : Summable (t · M) := (s.mul_right _).of_norm_bounded fun j => (h j).le m
  ⟨k, fun _ _ _ e a b c => (tsum_congr fun j => (h j).1 e a b c).trans ((k _ a).tsum_add (k _ c)), tsum_nonneg fun j => (h j).2,
    fun m => tsum_of_norm_bounded (E := ℝ) (s.hasSum.mul_right _) fun j => (h j).le m⟩

theorem built_periodic {T : Sheaves P} {ι : Type} [Fintype ι] {D : ι → P → ℝ} {R M} (e : ∀ i, T.Eff (D i)) (r : 0 ≤ R)
    (d : T.Dom R (∑ i, D i)) (k : T.Kills (∑ i, D i) M) : T.Built (fun N => ∃ i, T.LiesOn (D i) N) (T.cost (R + 1) * T.mass M) M := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have z := T.kills_zero.1 (by simpa using k)
    exact .zero z (by simp [z])
  let n := Fintype.card ι
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let A (j : ℕ) := ∑ k ∈ .range j, D ((Fintype.equivFin ι).symm (.ofNat n k))
  have full : A n = ∑ i, D i := by
    simp only [A, Finset.sum_range, Fin.ofNat_val_eq_self]; exact Equiv.sum_comp _ D
  have per (q s : ℕ) : A (n * q + s) = (q : ℝ) • ∑ i, D i + A s := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.cast_succ, add_comm (q : ℝ), add_smul, one_smul, add_assoc, ← ih, ← full, show n * (q + 1) + s = n + (n * q + s) by ring]
      exact (Finset.sum_range_add ..).trans (by simp only [A, Fin.ofNat, Nat.add_mod_left])
  obtain ⟨N, p, dom⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually (eventually_all.2 fun s : Fin n =>
    eventually_dom (T := T) (u := A s) (sum_mem fun _ _ => (e _).1)))).exists
  have q : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  refine (T.cut (R := R + 1) (k := n * N) (D := fun j => (N : ℝ)⁻¹ • A j) (by linarith) (by simp [A])
    (fun i j l => smul_le_smul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l) fun _ _ _ => (e _).2) q)
    (fun j l => ?_) (by rw [← add_zero (n * N), per]; simpa [A, p.ne'] using k)).mono fun _ ⟨j, _, k⟩ => ?_
  · rw [← Nat.div_add_mod j n, per]
    convert! ((d.smul (c := (j / n : ℕ)) (a := N) (by simpa using Nat.div_le_of_le_mul l)).add (dom (.ofNat n j))).smul (abs_of_nonneg q).le using 1
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  · simp only [A, ← smul_sub, Finset.sum_range_succ_sub_sum] at k
    exact ⟨_, k.liesOn.of_smul⟩

namespace Setup

variable (F : Setup Y) {Z f : P → ℝ} {l : Filter P} {a t : ℝ} {ζ : J → Poly P} {c : J → ℝ}

structure Concave (Z : P → ℝ) : Prop where
  div : Z ∈ Y.Div
  nonneg : 0 ≤ Z
  le : Z ≤ F.z
  on : Y.ConvexOn {p | 0 < Z p} (-Z)

theorem flat_z : Y.FlatOn {p | 0 < F.z p} F.z := by
  obtain ⟨A, a, b, e⟩ := F.unit
  have k (p) (h : 0 < F.z p) : F.z p = A p := by
    rw [← e] at h ⊢; exact max_eq_left (by simpa using h : 0 < A p).le
  exact ⟨⟨A, a, k⟩, _, b, fun p h => congrArg (-·) (k p h)⟩

theorem concave_z : F.Concave F.z := ⟨F.dom.div, F.nonneg, le_rfl, F.flat_z.2⟩

def near (Z : P → ℝ) (l : Filter P) : Filter P where
  sets := {S | ∃ E ∈ Y.Div, F.z ≤ᶠ[l] E ∧ ∀ p, 0 < F.z p → 0 < Z p → 0 < E p → p ∈ S}
  univ_sets := ⟨F.z, F.dom.div, .rfl, fun _ _ _ _ => trivial⟩
  sets_of_superset := fun ⟨E, d, e, h⟩ s => ⟨E, d, e, fun p a b c => s (h p a b c)⟩
  inter_sets := fun ⟨E, d, e, h⟩ ⟨E', d', e', h'⟩ => ⟨E ⊓ E', Space.inf_div d d', (e.and e').mono fun _ => le_inf_iff.2,
    fun p a b c => ⟨h p a b (lt_inf_iff.1 c).1, h' p a b (lt_inf_iff.1 c).2⟩⟩

theorem near_pos : ∀ᶠ p in F.near Z l, 0 < F.z p ∧ 0 < Z p := ⟨F.z, F.dom.div, .rfl, fun _ a b _ => ⟨a, b⟩⟩

variable {F}

theorem tendsto_near (d : F.z * f ∈ Y.Div) (h : Tendsto f l (𝓝 t)) : Tendsto f (F.near Z l) (𝓝 t) := by
  have k (a b : ℝ) (p : 0 < a + b * t) : ∀ᶠ p in F.near Z l, 0 < a + b * f p := by
    refine ⟨(2 / (a + b * t)) • (a • F.z + b • (F.z * f)), by have := F.dom.div; divisor, ?_, fun q z _ e => ?_⟩
    · filter_upwards [(((h.const_mul b).const_add a).const_mul (2 / (a + b * t))).eventually_const_le (u := 1) (by simp [p.ne'])] with q e
      have : 0 ≤ F.z q := F.nonneg q
      simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; nlinarith
    · have : 0 < a * F.z q + b * (F.z q * f q) := pos_of_mul_pos_right e (by positivity)
      exact pos_of_mul_pos_right (a := F.z q) (by linarith) z.le
  exact tendsto_order.2 ⟨fun a h => (k (-a) 1 (by linarith)).mono fun _ _ => by linarith,
    fun a h => (k a (-1) (by linarith)).mono fun _ _ => by linarith⟩

theorem exists_tendsto (h : F.Coord f) (U : Ultrafilter P) : ∃ t, Tendsto f (F.near Z U) (𝓝 t) :=
  let ⟨B, _, b⟩ := h.bdd
  let ⟨t, _, k⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds' (U.map f) (U.1.univ_mem' fun p => abs_le.1 (b p))
  ⟨t, tendsto_near (tame_div h.one) k⟩

def Locally (F : Setup Y) (Z : P → ℝ) (good : ∀ T : Sheaves P, T.Ob → Prop) : Prop :=
  ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < Z p) → ∃ S ∈ F.near Z U, ∀ D ∈ Y.Div, (∀ p, 0 < D p → D p ≤ Z p ∧ p ∈ S) →
    ∀ᶠ T in F.theories, ∀ N, T.LiesOn D N → good T N

theorem Locally.exists_cover {good} (k : F.Locally Z good) (d : Z ∈ Y.Div) (le : Z ≤ F.z) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → P → ℝ), (∀ i, E i ∈ Y.Div) ∧ (∀ p, 0 < Z p → ∃ i, Z p ≤ E i p) ∧
      ∀ᶠ T in F.theories, ∀ i N, T.LiesOn (Z ⊓ E i) N → good T N := by
  let I := {E // E ∈ Y.Div ∧ ∀ᶠ T in F.theories, ∀ N, T.LiesOn (Z ⊓ E) N → good T N}
  obtain ⟨s, cov⟩ : ∃ s : Finset I, ∀ p, 0 < Z p → ∃ i ∈ s, F.z p ≤ i.1 p := by
    by_contra! no
    choose p pos lt using no
    obtain ⟨S, ⟨E, e, l, sub⟩, g⟩ := k ((Ultrafilter.of atTop).map p) (univ_mem' (f := (Ultrafilter.of _).1) pos)
    let i : I := ⟨E, e, g _ (Space.inf_div d e) fun p m =>
      have m := lt_inf_iff.1 m; ⟨inf_le_left, sub p (m.1.trans_le (le p)) m.1 m.2⟩⟩
    obtain ⟨s, a, b⟩ := ((eventually_map.1 l).and (Ultrafilter.of_le _ (eventually_ge_atTop {i}))).exists
    exact (lt s i (Finset.singleton_subset_iff.1 b)).not_ge a
  exact ⟨s, inferInstance, (·.1.1), (·.1.2.1), fun p m => let ⟨i, a, b⟩ := cov p m; ⟨⟨i, a⟩, (le p).trans b⟩, eventually_all.2 (·.1.2.2)⟩

theorem eq_zero_of_locally {good : ℝ → ∀ T : Sheaves P, T.Ob → Prop} (d : Z ∈ Y.Div) (pos : 0 ≤ Z) (le : Z ≤ F.z)
    (k : ∀ ε > 0, F.Locally Z (good ε)) : ∀ᶠ T in F.theories, ∀ t b, 0 ≤ b → T.Additive (T.LiesOn Z) t →
      (∀ ε N, good ε T N → |t N| ≤ ε * b * T.mass N) → ∀ M, T.LiesOn Z M → t M = 0 := by
  have one (ε) (e : 0 < ε) : ∀ᶠ T in F.theories, ∀ (n : ℕ) R M, 0 ≤ R → T.Dom R ((n : ℝ) • Z) → T.Kills ((n : ℝ) • Z) M →
      T.Built (fun N => T.LiesOn Z N ∧ good ε T N) (T.cost (R + 1) * T.mass M) M := by
    obtain ⟨ι, _, E, div, cov, g⟩ := (k ε e).exists_cover d le
    have p (i) : 0 ≤ E i ⊔ 0 := le_sup_right
    obtain ⟨G, h, sum⟩ := Space.exists_parts (F := fun i => E i ⊔ 0) .univ (fun i => Space.sup_div (div i) (zero_mem _)) p d pos fun x =>
      (le_or_gt (Z x) 0).elim (·.trans (Finset.sum_nonneg (fun i _ => p i) x)) fun m => let ⟨i, l⟩ := cov x m
        l.trans (le_sup_left.trans (Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ i)) x)
    filter_upwards [g, F.rich (eventually_all.2 fun i => Space.eventually_div (h i).1)] with T g div n R M r dom kill
    rw [← sum, Finset.smul_sum] at dom kill
    refine (built_periodic (fun i => ⟨T.Div.smul_mem _ (div i), smul_nonneg n.cast_nonneg (h i).2.1⟩) r dom kill).mono fun N ⟨i, m⟩ => ?_
    have l (x) := le_inf_iff.1 ((h i).2.2 x)
    exact ⟨m.of_smul.mono fun x _ => (l x).1, g i N (m.of_smul.mono fun x z => le_inf (l x).1 ((le_sup_iff.1 (l x).2).resolve_right z.not_ge))⟩
  filter_upwards [F.rich (Space.eventually_div d), eventually_countable_forall.2 fun n : ℕ => one (1 / (n + 1)) Nat.one_div_pos_of_nat]
    with T d r t b p add le M ⟨n, kill⟩
  obtain ⟨R, l, dom⟩ := exists_dom (T.Div.smul_mem (n : ℝ) d)
  simpa using ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const b).mul_const _) fun j =>
    (r j n R M (by linarith) dom kill).abs_le (thick_liesOn Z) (fun _ => And.left) add (by positivity) fun N g => le _ N g.2

theorem Concave.isTest (h : F.Concave Z) {good : ℝ → ∀ T : Sheaves P, T.Ob → Prop} (k : ∀ ε > 0, F.Locally Z (good ε)) :
    ∀ᶠ T in F.theories, ∀ t a b, 0 ≤ a → 0 ≤ b → T.Additive (T.LiesOn Z) t →
      (∀ ε N, good ε T N → |t N| ≤ (a + ε) * b * T.mass N) → T.IsTest (T.LiesOn Z) (a * b * 4 ^ F.C) t := by
  have one (ε) (e : 0 < ε) : ∀ᶠ T in F.theories, ∀ t a, 0 ≤ a → T.Additive (T.LiesOn Z) t →
      (∀ N, good ε T N → |t N| ≤ a * T.mass N) → T.IsTest (T.LiesOn Z) (a * T.cost 1 ^ 2) t := by
    obtain ⟨ι, _, E, d, cov, g⟩ := (k ε e).exists_cover h.div h.le
    filter_upwards [g, F.rich (Space.eventually_isTest E d h.div h.nonneg h.on 1 (by simpa using cov) le_rfl)] with T g r t a p add le
    exact r t a p add fun i N m => le N (g i N m)
  filter_upwards [F.fits, eventually_countable_forall.2 fun n : ℕ => one (1 / (n + 1)) Nat.one_div_pos_of_nat] with T f r t a b p q add le
  refine ⟨add, by positivity, fun {M} m => ge_of_tendsto' (x := atTop) ?_ fun n => (r n t _ (by positivity) add (le _)).le m⟩
  convert (((tendsto_one_div_add_atTop_nhds_zero_nat.const_add a).mul_const b).mul_const (T.cost 1 ^ 2)).mul_const (T.mass M) using 3
  rw [Objects.cost, pow_right_comm, f.dim]; norm_num

structure Series (F : Setup Y) (Z : P → ℝ) (ζ : J → Poly P) (c : J → ℝ) : Prop where
  le : Z ≤ F.z
  mem (j) : ζ j ∈ F.polys
  bound (j) : ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → T.IsTest (T.LiesOn Z) (c j * b) (T.op (ζ j) χ)
  summable : Summable c

theorem exists_series {ζ} (m : ζ ∈ F.polys) (d : Z ∈ Y.Div) (le : Z ≤ F.z) : ∃ c, F.Series Z (fun _ : Unit => ζ) c :=
  let ⟨c, b⟩ := exists_bound m; ⟨fun _ => c, le, fun _ => m, fun _ => b.2 Z d fun p _ => ⟨le p, trivial⟩, .of_finite⟩

@[simp] theorem series_unit (T : Sheaves P) (ζ χ) : series T (fun _ : Unit => ζ) χ = T.op ζ χ := by ext; simp [series]

variable [Countable J] {W : P → ℝ}

theorem Series.isTest (s : F.Series Z ζ c) : ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ →
    (∀ M, T.LiesOn Z M → Summable fun j => T.op (ζ j) χ M) ∧ T.IsTest (T.LiesOn Z) ((∑' j, c j) * b) (series T ζ χ) :=
  (eventually_countable_forall.2 s.bound).mono fun _ h b χ t =>
    tsum_mul_right (a := b) (f := c) ▸ isTest_tsum (s.summable.mul_right b) fun j => h j b χ t

def LocalLE (F : Setup Y) (Z : P → ℝ) (ζ : J → Poly P) (a : ℝ) : Prop :=
  ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < Z p) → ∃ x, HasSum (fun j => F.cls (F.near Z U) (ζ j)) x ∧ ‖x‖ ≤ a

theorem Series.near (s : F.Series Z ζ c) {x} (h : HasSum (fun j => F.cls l (ζ j)) x) (lt : ‖x‖ < a) :
    ∃ S ∈ l, ∀ D ∈ Y.Div, (∀ p, 0 < D p → D p ≤ Z p ∧ p ∈ S) → ∀ᶠ T in F.theories, ∀ N, T.LiesOn D N →
      ∀ b χ, T.IsTest (T.LiesOn Z) b χ → |series T ζ χ N| ≤ a * b * T.mass N := by
  obtain ⟨r, p, q⟩ := exists_between lt
  obtain ⟨I, head, tail⟩ := ((Tendsto.eventually_lt_const p (Tendsto.norm h)).and
    ((tendsto_tsum_compl_atTop_zero c).eventually_le_const (sub_pos.2 q))).exists
  rw [← map_sum] at head
  obtain ⟨S, m, k⟩ := exists_of_norm (sum_mem fun j _ => s.mem j) head
  refine ⟨S, m, fun D d le => ?_⟩
  filter_upwards [k.2 D d fun p m => (le p m).imp_left (·.trans (s.le p)), eventually_countable_forall.2 s.bound] with T k all N n b χ t
  have sub (M) (m : T.LiesOn D M) : T.LiesOn Z M := m.mono fun p m => (le p m).1
  have u := (k b χ (t.mono sub)).le n
  have v := (isTest_tsum ((s.summable.subtype (· ∉ I)).mul_right b) fun j => all j.1 b χ t).2.le (sub N n)
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply] at u
  rw [tsum_mul_right] at v
  rw [series, ← ((isTest_tsum (s.summable.mul_right b) fun j => all j b χ t).1 N (sub N n)).sum_add_tsum_subtype_compl I]
  exact (abs_add_le _ _).trans ((add_le_add u (v.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tail t.2)
    (T.mass_nonneg N)))).trans_eq (by ring))

theorem Series.locally (s : F.Series Z ζ c) (h : W ≤ Z) (k : F.LocalLE W ζ a) (ε) (e : 0 < ε) :
    F.Locally W fun T N => ∀ b χ, T.IsTest (T.LiesOn Z) b χ → |series T ζ χ N| ≤ (a + ε) * b * T.mass N := fun U u =>
  let ⟨_, sum, le⟩ := k U u
  let ⟨S, m, r⟩ := s.near sum (lt_add_of_le_of_pos le e)
  ⟨S, m, fun D d le => r D d fun p m => (le p m).imp_left (·.trans (h p))⟩

theorem Series.norm_le (s : F.Series Z ζ c) (h : F.Concave W) (le : W ≤ Z) (p : 0 ≤ a) (k : F.LocalLE W ζ a) :
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → T.IsTest (T.LiesOn W) (a * b * 4 ^ F.C) (series T ζ χ) := by
  filter_upwards [h.isTest (s.locally le k), s.isTest] with T r add b χ t
  exact r _ a b p t.2 ((add b χ t).2.1.mono fun _ m => m.mono fun p _ => le p) fun ε N g => g b χ t

theorem Series.eq_zero (s : F.Series Z ζ c) (d : W ∈ Y.Div) (pos : 0 ≤ W) (le : W ≤ Z) (k : F.LocalLE W ζ 0) :
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → ∀ M, T.LiesOn W M → series T ζ χ M = 0 := by
  filter_upwards [eq_zero_of_locally d pos (le.trans s.le) (s.locally le k), s.isTest] with T r add b χ t
  exact r _ b t.2 ((add b χ t).2.1.mono fun _ m => m.mono fun p _ => le p) fun ε N g => by simpa using g b χ t

theorem bound_of_local {ζ} (m : ζ ∈ F.polys) (k : ∀ Z (U : Ultrafilter P), F.cls (F.near Z U) ζ = 0) : F.Bound .univ ζ 0 := by
  refine ⟨le_rfl, fun D d le => ?_⟩
  have d := Space.sup_div d (zero_mem _)
  obtain ⟨c, s⟩ := exists_series m d (sup_le (fun p => (le_or_gt (D p) 0).elim (·.trans (F.nonneg p)) fun m => (le p m).1) F.nonneg)
  filter_upwards [s.eq_zero d le_sup_right le_rfl fun U _ => ⟨_, hasSum_unique _, by simp [k]⟩] with T r b χ t
  rw [liesOn_sup_zero] at r
  exact ⟨(thick_liesOn D).additive_op t.1 ζ, by simp, fun m => by simpa using r b χ t _ m⟩

theorem Concave.norm_le (h : F.Concave Z) {ζ} (m : ζ ∈ F.polys) (p : 0 ≤ a)
    (k : ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < Z p) → ‖F.cls (F.near Z U) ζ‖ ≤ a) :
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → T.IsTest (T.LiesOn Z) (a * b * 4 ^ F.C) (T.op ζ χ) := by
  obtain ⟨c, s⟩ := exists_series m h.div h.le
  simpa using s.norm_le h le_rfl p fun U u => ⟨_, hasSum_unique _, k U u⟩

end Setup

end FormsAsCovers.Infinity.Norm
