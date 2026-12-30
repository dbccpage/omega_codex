import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Polynomial IntermediateField

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v)
include hv

theorem abv_sum_le_of_forall_le {ι : Type} {s : Finset ι} {f : ι → F} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) : v (∑ i ∈ s, f i) ≤ r :=
  Finset.sum_induction f (fun x => v x ≤ r) (fun a b x y => (hv a b).trans (max_le x y)) (by simpa) h

theorem et_alt {a b : F} {r : ℝ} (x : v a < r) (y : v b < r) : v (a + b) < r := (hv a b).trans_lt (max_lt x y)

theorem abv_sum_lt_one_of_forall_lt_one {ι : Type} {s : Finset ι} {f : ι → F} (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 :=
  Finset.sum_induction f (fun x => v x < 1) (fun _ _ => et_alt hv) (by simp) h

theorem et_tr {a b c : F} (x : v (a - b) < 1) (y : v (b - c) < 1) : v (a - c) < 1 := by
  simpa using et_alt hv x y

theorem et_int {a b : F} (x : v (a - b) < 1) (y : v a ≤ 1) : v b ≤ 1 := by
  have := (hv a (-(a - b))).trans (max_le y (by rw [v.map_neg]; exact x.le))
  simpa using this

def abvIntegerSubring : Subring F where
  carrier := {x | v x ≤ 1}
  mul_mem' := fun {a b} x y => by simpa using mul_le_one₀ x (v.nonneg b) y
  one_mem' := by simp
  add_mem' := fun {a b} x y => (hv a b).trans (max_le x y)
  zero_mem' := by simp
  neg_mem' := fun {a} x => by simpa using x

omit hv in
theorem abv_mul_lt_of_lt_of_le_one {a b : F} {r : ℝ} (x : v a < r) (y : v b ≤ 1) : v (a * b) < r := by
  rw [map_mul]; exact (mul_le_of_le_one_right (v.nonneg a) y).trans_lt x

theorem et_prod {ι : Type} {s : Finset ι} {f g : ι → F} (h : ∀ i ∈ s, v (f i) ≤ 1 ∧ v (f i - g i) < 1) : v (∏ i ∈ s, f i - ∏ i ∈ s, g i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (by simp)
    have := et_alt hv (abv_mul_lt_of_lt_of_le_one h1.2 ((abvIntegerSubring hv).prod_mem fun i hi => (h i (Finset.mem_insert_of_mem hi)).1))
      (abv_mul_lt_of_lt_of_le_one (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (et_int hv h1.2 h1.1))
    convert this using 2
    ring

variable {p : ℕ} [hp : Fact p.Prime]

theorem et_frob (h : v p < 1) (n : ℕ) {x y : F} (a : v x ≤ 1) (b : v y ≤ 1) : v ((x + y) ^ p ^ n - (x ^ p ^ n + y ^ p ^ n)) < 1 := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨x, a⟩ : abvIntegerSubring hv) ⟨y, b⟩ n
  have e' : (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n + p * x * y * r := by simpa using congrArg (abvIntegerSubring hv).subtype e
  rw [e', add_sub_cancel_left]
  exact abv_mul_lt_of_lt_of_le_one (abv_mul_lt_of_lt_of_le_one (abv_mul_lt_of_lt_of_le_one h a) b) r.2

theorem abv_sum_pow_sub_sum_pow_lt_one (h : v p < 1) {ι : Type} {s : Finset ι} {f : ι → F} (a : ∀ i ∈ s, v (f i) ≤ 1) : v ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.out.ne_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have b := fun i hi => a i (Finset.mem_insert_of_mem hi)
    have := et_frob hv h 1 (a i (by simp)) (abv_sum_le_of_forall_le hv zero_le_one b)
    rw [pow_one] at this
    exact et_tr hv this (by simpa using ih b)

omit hp in
theorem abv_coeff_le_of_eval_le (x : Fin p → F) (h : ∀ i, v (x i) ≤ 1) (h' : ∀ i j, i ≠ j → 1 ≤ v (x i - x j)) (P : F[X]) (hP : P.degree < p) {r : ℝ} (hr : 0 ≤ r)
    (e : ∀ i, v (P.eval (x i)) ≤ r) (k : ℕ) : v (P.coeff k) ≤ r := by
  classical
  have inj : Set.InjOn x (Finset.univ : Finset (Fin p)) := fun i _ j _ c => by
    by_contra d
    have := h' i j d
    rw [c, sub_self, map_zero] at this
    linarith
  have hC : ∀ c, v c ≤ 1 → C c ∈ (mapRingHom (abvIntegerSubring hv).subtype).range := fun c a => ⟨C ⟨c, a⟩, by simp⟩
  rw [Lagrange.eq_interpolate (f := P) inj (by simpa using hP), Lagrange.interpolate_apply, finsetSum_coeff]
  refine abv_sum_le_of_forall_le hv hr fun i _ => ?_
  have : Lagrange.basis Finset.univ x i ∈ (mapRingHom (abvIntegerSubring hv).subtype).range :=
    Subring.prod_mem _ fun j hj => mul_mem (hC _ (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h' _ _ (Finset.ne_of_mem_erase hj).symm))) (sub_mem ⟨X, by simp⟩ (hC _ (h j)))
  obtain ⟨Q, hQ⟩ := this
  rw [coeff_C_mul, ← hQ, map_mul, coe_mapRingHom, coeff_map]
  exact (mul_le_of_le_one_right (v.nonneg _) (Q.coeff k).2).trans (e i)

omit hp in
theorem et_coef (x : Fin p → F) (h : ∀ i, v (x i) ≤ 1) (h' : ∀ i j, i ≠ j → 1 ≤ v (x i - x j)) (b : Fin p → F) {r : ℝ} (hr : 0 ≤ r)
    (e : ∀ j, v (∑ i, b i * x j ^ i.1) ≤ r) (k : Fin p) : v (b k) ≤ r := by
  have := abv_coeff_le_of_eval_le hv x h h' _ (degree_sum_fin_lt b) hr (by simpa [eval_finsetSum] using e) k
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

theorem et_span {K : Type} [Field K] [Algebra K F] (τ : Fin p → F →+* F) (hτ : ∀ i c, τ i (algebraMap K F c) = algebraMap K F c)
    (hi : ∀ i a, v (τ i a) = v a) {y w : F} {c : K} (hy : y ^ p = algebraMap K F c) (hw : w ∈ K⟮y⟯) (h : v w ≤ 1)
    (h' : ∀ i j, i ≠ j → 1 ≤ v (τ i w - τ j w)) (a : F) (ha : a ∈ K⟮y⟯) :
    ∃ b : Fin p → K, a = ∑ i, algebraMap K F (b i) * w ^ i.1 ∧ ∀ i, v (algebraMap K F (b i)) ≤ v a := by
  have key : ∀ (b : Fin p → K) k, v (algebraMap K F (b k)) ≤ v (∑ i, algebraMap K F (b i) * w ^ i.1) := fun b =>
    et_coef hv (fun i => τ i w) (fun i => by rwa [hi]) h' _ (v.nonneg _) fun j => by
      rw [← hi j (∑ i, algebraMap K F (b i) * w ^ i.1)]
      simp [hτ]
  have hm := monic_X_pow_sub_C c hp.out.ne_zero
  have h0 : aeval y (X ^ p - C c) = 0 := by simp [hy]
  have hI : IsIntegral K y := ⟨_, hm, h0⟩
  have := adjoin.finiteDimensional hI
  have li : LinearIndependent K fun i : Fin p => (⟨w, hw⟩ : K⟮y⟯) ^ i.1 := by
    refine Fintype.linearIndependent_iff.mpr fun b hb k => ?_
    have e : ∑ i, algebraMap K F (b i) * w ^ i.1 = 0 := by simpa [Algebra.smul_def] using congrArg Subtype.val hb
    have := key b k
    rw [e, map_zero] at this
    simpa using le_antisymm this (v.nonneg _)
  have sp := li.span_eq_top_of_card_eq_finrank' (le_antisymm li.fintype_card_le_finrank (by
    rw [adjoin.finrank hI, Fintype.card_fin]
    simpa using natDegree_le_natDegree (minpoly.min K y hm h0)))
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (sp.ge (Submodule.mem_top (x := ⟨a, ha⟩)))
  have e : a = ∑ i, algebraMap K F (b i) * w ^ i.1 := by simpa [Algebra.smul_def] using congrArg Subtype.val hb.symm
  exact ⟨b, e, e ▸ key b⟩

omit hp in
theorem abv_pow_sub_one_le_abv_sub_one {x : F} (h : v x ≤ 1) (n : ℕ) : v (x ^ n - 1) ≤ v (x - 1) := by
  rw [← geom_sum_mul, map_mul]
  exact mul_le_of_le_one_left (v.nonneg _) ((abvIntegerSubring hv).sum_mem fun i _ => pow_mem (show x ∈ abvIntegerSubring hv from h) i)

omit hv in
theorem et_one {x : F} (h : v (x ^ p) = 1) : v x = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg x) hp.out.ne_zero).mp (by rwa [← map_pow])

omit hv in
theorem et_le1 {x : F} {n : ℕ} (hn : n ≠ 0) (h : v (x ^ n) ≤ 1) : v x ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg x) hn).mp (by rwa [← map_pow])

theorem abv_primitiveRoot_pow_sub_one_eq {ω : F} (h : IsPrimitiveRoot ω p) {i : ℕ} (h0 : 0 < i) (hi : i < p) : v (ω ^ i - 1) = v (ω - 1) := by
  have a : v ω = 1 := et_one (by rw [h.1, map_one])
  refine le_antisymm (abv_pow_sub_one_le_abv_sub_one hv a.le i) ?_
  obtain ⟨k, -, e⟩ := (h.pow_of_coprime i (Nat.coprime_of_lt_prime h0.ne' hi hp.out).symm).eq_pow_of_pow_eq_one h.1
  have := abv_pow_sub_one_le_abv_sub_one hv (x := ω ^ i) (by simp [a]) k
  rwa [e] at this

theorem et_df {ω : F} (h : IsPrimitiveRoot ω p) (i j : Fin p) (e : i ≠ j) : v (ω ^ i.1 - ω ^ j.1) = v (ω - 1) := by
  have a : v ω = 1 := et_one (by rw [h.1, map_one])
  wlog l : j < i generalizing i j
  · rw [v.map_sub]; exact this j i e.symm (lt_of_le_of_ne (not_lt.mp l) e)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j.1 ≤ i.1 from l.le)
  have : j.1 < i.1 := l
  have := i.2
  rw [hk, pow_add, ← mul_sub_one, map_mul, map_pow, a, one_pow, one_mul, abv_primitiveRoot_pow_sub_one_eq hv h (by omega) (by omega)]

theorem abv_primitiveRoot_sub_one_pow_eq_abv_prime {ω : F} (h : IsPrimitiveRoot ω p) : v (ω - 1) ^ (p - 1) = v p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  have := congrArg v h.prod_one_sub_pow_eq_order
  rw [map_prod, Finset.prod_congr rfl (g := fun _ => v (ω - 1)) fun k hk => by
    rw [v.map_sub, abv_primitiveRoot_pow_sub_one_eq hv h (by omega) (by simpa using hk)]] at this
  simpa using this

theorem et_y {ω y G : F} (h : IsPrimitiveRoot ω p) (hG : v G ≤ 1) (e : y ^ p = 1 + (ω - 1) ^ p * G) : v (y - 1) ≤ v (ω - 1) := by
  by_contra! c
  have a : v ω = 1 := et_one (by rw [h.1, map_one])
  have := congrArg (fun P => v (eval y P)) (X_pow_sub_C_eq_prod h hp.out.pos (one_pow p))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one, map_prod, e, add_sub_cancel_left] at this
  rw [Finset.prod_congr rfl (g := fun _ => v (y - 1)) fun k _ => by
    rw [← hv.add_eq_left_of_lt (b := y - 1) (a := 1 - ω ^ k) v.map_neg (by rw [v.map_sub]; exact (abv_pow_sub_one_le_abv_sub_one hv a.le k).trans_lt c)]; simp] at this
  have b := abv_mul_lt_of_lt_of_le_one (v := v) (a := (ω - 1) ^ p) (by rw [map_pow]; exact pow_lt_pow_left₀ c (v.nonneg _) hp.out.ne_zero) hG
  simp [this] at b

theorem et_const {k : Type} [Field k] [IsAlgClosed k] [Algebra k F] (u : Fin p → k) (h : ∀ i, v (algebraMap k F (u i)) ≤ 1)
    (h' : ∀ i j, i ≠ j → 1 ≤ v (algebraMap k F (u i) - algebraMap k F (u j))) (a : Fin p → F) (ha : v (a 0) ≤ 1)
    (e : ∀ j, ∃ c, v (∏ i, (algebraMap k F (u j) - a i) - algebraMap k F c) < 1) : ∃ c, v (a 0 - algebraMap k F c) < 1 := by
  classical
  choose c hc using e
  have inj : Set.InjOn u (Finset.univ : Finset (Fin p)) := fun i _ j _ c => by
    by_contra d
    have := h' i j d
    rw [c, sub_self, map_zero] at this
    linarith
  have dl : (Lagrange.interpolate Finset.univ u c).degree < (Lagrange.nodal Finset.univ u).degree := by
    rw [Lagrange.degree_nodal]; exact Lagrange.degree_interpolate_lt _ inj
  have gm := Lagrange.nodal_monic.add_of_left dl
  have gd := degree_add_eq_left_of_degree_lt dl
  have ge : ∀ j, eval (u j) (Lagrange.nodal Finset.univ u + Lagrange.interpolate Finset.univ u c) = c j := fun j => by
    rw [eval_add, Lagrange.eval_nodal_at_node (by simp), Lagrange.eval_interpolate_at_node _ inj (by simp), zero_add]
  generalize Lagrange.nodal Finset.univ u + Lagrange.interpolate Finset.univ u c = g at gm gd ge
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => v (∏ i, (algebraMap k F (u j) - a i) - algebraMap k F (c j))
  have := abv_coeff_le_of_eval_le hv _ h h' (Lagrange.nodal Finset.univ a - g.map (algebraMap k F))
    ((degree_sub_lt_left (by simp [gd, Lagrange.degree_nodal]) Lagrange.nodal_monic.ne_zero
      (by rw [Lagrange.nodal_monic, gm.map _])).trans_eq (by simp [Lagrange.degree_nodal])) (v.nonneg _)
    fun i => le_of_eq_of_le (by rw [eval_sub, Lagrange.eval_nodal, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, ge]) (hj i)
  have b : v (eval (a 0) (Lagrange.nodal Finset.univ a - g.map (algebraMap k F))) < 1 := by
    rw [eval_eq_sum_range]
    exact abv_sum_lt_one_of_forall_lt_one hv fun i _ => abv_mul_lt_of_lt_of_le_one ((this i).trans_lt (hc j)) (pow_mem (show a 0 ∈ abvIntegerSubring hv from ha) i)
  rw [eval_sub, Lagrange.eval_nodal_at_node (by simp), zero_sub, v.map_neg, eval_map_algebraMap,
    (IsAlgClosed.splits g).eq_prod_roots_of_monic gm, map_multiset_prod] at b
  by_contra! n
  refine b.not_ge (Multiset.prod_induction (fun x => 1 ≤ v x) _ (fun x y s t => by simpa using one_le_mul_of_one_le_of_one_le s t) (by simp) ?_)
  simp only [Multiset.mem_map]
  rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩
  simpa using n r
end ProPGrothendieck.CurveTowers.F
