import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.LinearCombination

namespace Grand.Mirror
open Polynomial

variable {A B : Type*} [CommRing A] [CommRing B] {p n m D e e' : ℕ} {t z z' c δ x y : A} {a k : ℤ}

def lift (p n : ℕ) (t z : A) : A := (fun z => z ^ p - t)^[n] z

@[simp] theorem lift_zero : lift p 0 t z = z := rfl

theorem lift_succ : lift p (n + 1) t z = lift p n t z ^ p - t := Function.iterate_succ_apply' ..

@[simp] theorem map_lift {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F) : f (lift p n t z) = lift p n (f t) (f z) := by
  induction n <;> simp [lift_succ, *]

theorem dvd_lift_sub : z ^ p - z - t ∣ lift p n t z - z := by
  induction n with
  | zero => simp
  | succ n h =>
    convert (h.trans (sub_dvd_pow_sub_pow _ _ p)).add dvd_rfl using 1
    rw [lift_succ]; ring

theorem geom_mem (q : p.Prime) {I : Ideal A} (h : (p : A) ∈ I) (l : x - y ∈ I) : ∑ i ∈ .range p, x ^ i * y ^ (p - 1 - i) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 l, geom_sum₂_self]
  rw [← map_natCast (Ideal.Quotient.mk I), h, zero_mul]

theorem lift_mem (q : p.Prime) {I : Ideal A} (h : (p : A) ∈ I) (l : z ^ p - z - t ∈ I) (n) : lift p n t z ^ p - lift p n t z - t ∈ I ^ (n + 1) := by
  induction n with
  | zero => simpa
  | succ n i =>
    have i : lift p (n + 1) t z - lift p n t z ∈ I ^ (n + 1) := by rwa [lift_succ, sub_right_comm]
    have := Ideal.mul_mem_mul (geom_mem q h (Ideal.pow_le_self (by simp) i)) i
    rw [geom_sum₂_mul, ← pow_succ'] at this
    convert this using 1
    rw [sub_sub, sub_right_inj, lift_succ]; ring

theorem pow_dvd_lift (q : p.Prime) (h : (p : A) ^ D = 0) (l : z ^ p - z - t ∈ Ideal.span {(p : A), x}) (b : D + m ≤ n) :
    x ^ m ∣ lift p n t z ^ p - lift p n t z - t := by
  have := Ideal.pow_le_pow_right (b.trans n.le_succ) (lift_mem q (Ideal.subset_span (by simp)) l n)
  rw [Ideal.span_insert] at this
  simpa [Ideal.span_singleton_pow, h, Ideal.mem_span_singleton] using Ideal.sup_pow_add_le_pow_sup_pow this

theorem root_unique (q : p.Prime) (h : IsNilpotent (p : A)) (l : IsNilpotent (z - z')) (e : z ^ p - z = z' ^ p - z') : z = z' := by
  have u := (mem_nilradical.1 (geom_mem q (I := nilradical A) h l)).isUnit_sub_one
  rw [← sub_eq_zero, ← u.mul_right_eq_zero, sub_mul, geom_sum₂_mul]
  linear_combination e

theorem dvd_intCast_pow_sub (q : p.Prime) (a : ℤ) : (p : A) ∣ a ^ p - a := by
  have := Fact.mk q
  have : (p : ℤ) ∣ a ^ p - a := by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using map_dvd (Int.castRingHom A) this

def tame (p : ℕ) (c δ : A) (e : ℕ) : Submodule ℤ A := .span ℤ {x | ∃ m i n, n ≤ e + p * (m + i) ∧ x = p ^ m * c ^ n * δ ^ i}

theorem monomial_mem_tame (m i n) (h : n ≤ e + p * (m + i)) : p ^ m * c ^ n * δ ^ i ∈ tame p c δ e := Submodule.subset_span ⟨m, i, n, h, rfl⟩

theorem tame_mono (h : x ∈ tame p c δ e) (l : e ≤ e') : x ∈ tame p c δ e' :=
  Submodule.span_mono (by rintro _ ⟨m, i, n, h, rfl⟩; exact ⟨m, i, n, by omega, rfl⟩) h

theorem tame_mul (h : x ∈ tame p c δ e) (h' : y ∈ tame p c δ e') : x * y ∈ tame p c δ (e + e') := by
  have := Submodule.mul_mem_mul h h'
  rw [tame, tame, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨m, i, n, h, rfl⟩, _, ⟨m', i', n', h', rfl⟩, rfl⟩
  exact ⟨m + m', i + i', n + n', by nlinarith, by ring⟩

theorem pow_mem_tame (h : n ≤ e) : c ^ n ∈ tame p c δ e := by simpa using monomial_mem_tame (p := p) (c := c) (δ := δ) 0 0 n h

theorem intCast_mul_mem_tame (a : ℤ) (h : x ∈ tame p c δ e) : a * x ∈ tame p c δ e := by simpa using Submodule.smul_mem _ a h

theorem intCast_mem_tame (a : ℤ) : (a : A) ∈ tame p c δ e := by
  simpa using intCast_mul_mem_tame a (pow_mem_tame (p := p) (c := c) (δ := δ) e.zero_le)

theorem var_mem_tame : δ ∈ tame p c δ e := by simpa using monomial_mem_tame (p := p) (c := c) (δ := δ) (e := e) 0 1 0 (by simp)

theorem tame_pow (h : x ∈ tame p c δ e) (n : ℕ) : x ^ n ∈ tame p c δ (n * e) := by
  induction n with
  | zero => simpa using intCast_mem_tame (p := p) (c := c) (δ := δ) (e := 0) 1
  | succ n i => simpa [pow_succ, add_mul] using tame_mul i h

theorem prime_mul_mem_tame (h : x ∈ tame p c δ (e + p)) : p * x ∈ tame p c δ e := by
  refine (Submodule.span_le (p := (tame p c δ e).comap (LinearMap.mulLeft ℤ (p : A)))).2 ?_ h
  rintro _ ⟨m, i, n, h, rfl⟩
  exact Submodule.subset_span ⟨m + 1, i, n, by nlinarith, by simp; ring⟩

theorem exists_add_pow_tame (q : p.Prime) (h : x ∈ tame p c δ 1) (h' : y ∈ tame p c δ 1) : ∃ r ∈ tame p c δ p, (x + y) ^ p = x ^ p + y ^ p + p * r := by
  refine ⟨∑ i ∈ .Ioo 0 p, ((p.choose i / p : ℕ) : ℤ) * (x ^ i * y ^ (p - i)), sum_mem fun i m => intCast_mul_mem_tame _ ?_, ?_⟩
  · exact tame_mono (tame_mul (tame_pow h i) (tame_pow h' _)) (by simp at m; omega)
  rw [add_pow, Finset.sum_range_succ, Finset.range_eq_Ico, ← Finset.Ioo_insert_left q.pos, Finset.sum_insert (by simp), Finset.mul_sum]
  have : ∀ i ∈ Finset.Ioo 0 p, x ^ i * y ^ (p - i) * p.choose i = p * (((p.choose i / p : ℕ) : ℤ) * (x ^ i * y ^ (p - i))) := fun i m => by
    simp only [Finset.mem_Ioo] at m
    conv_lhs => rw [← Nat.mul_div_cancel' (q.dvd_choose_self m.1.ne' m.2)]
    rw [Int.cast_natCast, Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl this]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self, Nat.choose_self]; ring

def branch (p n : ℕ) (a k : ℤ) (c δ : A) : A := lift p n ((c - c ^ p) * (a + δ)) (k - c * a)

@[simp] theorem map_branch {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F) : f (branch p n a k c δ) = branch p n a k (f c) (f δ) := by
  simp [branch]

theorem site_mem_tame : k - c * a ∈ tame p c δ 1 :=
  sub_mem (intCast_mem_tame k) (by simpa [mul_comm] using intCast_mul_mem_tame a (pow_mem_tame (p := p) (c := c) (δ := δ) le_rfl (n := 1)))

theorem exists_site_pow (q : p.Prime) (a k : ℤ) (c δ : A) : ∃ r ∈ tame p c δ p, (k - c * a) ^ p - (k - c * a) = (c - c ^ p) * a + p * r := by
  obtain ⟨r, m, e⟩ := exists_add_pow_tame q (intCast_mem_tame k) (intCast_mul_mem_tame (-a) (pow_mem_tame (c := c) (δ := δ) le_rfl))
  obtain ⟨u, h⟩ := dvd_intCast_pow_sub (A := ℤ) q k
  obtain ⟨v, h'⟩ := dvd_intCast_pow_sub (A := ℤ) q (-a)
  refine ⟨r + u + v * c ^ p, add_mem (add_mem m (intCast_mem_tame u)) (intCast_mul_mem_tame v (pow_mem_tame le_rfl)), ?_⟩
  have h := congr(($h : A))
  have h' := congr(($h' : A))
  rw [show (k : A) - c * a = k + (-a : ℤ) * c ^ 1 by push_cast; ring, e, mul_pow]
  push_cast at h h' ⊢
  linear_combination h + c ^ p * h'

theorem site_mem_span (q : p.Prime) : (k - c * a) ^ p - (k - c * a) - (c - c ^ p) * (a + δ) ∈ Ideal.span {(p : A), (c - c ^ p) * δ} := by
  obtain ⟨r, -, e⟩ := exists_site_pow q a k c δ
  exact Ideal.mem_span_pair.2 ⟨r, -1, by rw [e]; ring⟩

theorem branch_sub_mem_span (q : p.Prime) : branch p n a k c δ - (k - c * a) ∈ Ideal.span {(p : A), (c - c ^ p) * δ} :=
  Ideal.mem_of_dvd _ dvd_lift_sub (site_mem_span q)

theorem pow_dvd_branch (q : p.Prime) (h : (p : A) ^ D = 0) (b : D + m ≤ n) :
    ((c - c ^ p) * δ) ^ m ∣ branch p n a k c δ ^ p - branch p n a k c δ - (c - c ^ p) * (a + δ) := pow_dvd_lift q h (site_mem_span q) b

theorem branch_root (q : p.Prime) (h : (p : A) ^ D = 0) (d : ((c - c ^ p) * δ) ^ m = 0) (b : D + m ≤ n) :
    branch p n a k c δ ^ p - branch p n a k c δ = (c - c ^ p) * (a + δ) := by
  simpa [d, sub_eq_zero] using pow_dvd_branch (a := a) (k := k) (c := c) (δ := δ) q h b

theorem branch_sub_mem_tame (q : p.Prime) : branch p n a k c δ - (k - c * a) ∈ tame p c δ 0 := by
  induction n with
  | zero => simp [branch]
  | succ n i =>
    obtain ⟨r, m, e⟩ := exists_site_pow q a k c δ
    obtain ⟨s, m', e'⟩ := exists_add_pow_tame q (tame_mono i zero_le_one) (site_mem_tame (a := a) (k := k))
    convert add_mem (add_mem (tame_mono (tame_pow i p) (e' := 0) (by simp)) (prime_mul_mem_tame (tame_mono (add_mem m m') (by simp))))
      (sub_mem (monomial_mem_tame 0 1 p (by simp)) (monomial_mem_tame 0 1 1 (by simpa using q.one_le))) using 1
    rw [sub_add_cancel] at e'
    rw [branch, lift_succ, ← branch]
    linear_combination e + e'

theorem branch_mem_tame (q : p.Prime) : branch p n a k c δ ∈ tame p c δ 1 := by
  simpa using add_mem (tame_mono (branch_sub_mem_tame (n := n) (a := a) (k := k) (c := c) (δ := δ) q) zero_le_one) (site_mem_tame (a := a) (k := k))

theorem natDegree_coeff_of_tame (h : (p : A) ^ D = 0) {f : A[X][X]} (t : f ∈ tame p (C X : A[X][X]) X e) (i) : (f.coeff i).natDegree ≤ e + p * (D + i) := by
  induction t using Submodule.span_induction with
  | zero => simp
  | add f g _ _ a b => simpa using natDegree_add_le_of_degree_le a b
  | smul a f _ b => rw [coeff_smul]; exact (natDegree_smul_le ..).trans b
  | mem f m =>
    obtain ⟨m, j, n, l, rfl⟩ := m
    rw [show ((p : A[X][X]) ^ m * C X ^ n) = C (C ((p : A) ^ m) * X ^ n) by simp, coeff_C_mul_X_pow]
    split_ifs with u
    swap; · simp
    obtain b | b := le_total D m
    · simp only [pow_eq_zero_of_le b h]; simp
    · exact (natDegree_C_mul_X_pow_le ..).trans (by subst u; nlinarith)

def component (p n : ℕ) (k : ℤ) (c x : A) : A := lift p n ((c - c ^ p) * x) k

theorem component_eq_branch : component p n k c x = branch p n 0 k c x := by simp [component, branch]

@[simp] theorem map_component {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F) : f (component p n k c x) = component p n k (f c) (f x) := by
  simp [component]

theorem component_root (q : p.Prime) (h : (p : A) ^ D = 0) (d : (c - c ^ p) ^ m = 0) (b : D + m ≤ n) :
    component p n k c x ^ p - component p n k c x = (c - c ^ p) * x := by
  simpa [component_eq_branch] using branch_root (a := 0) (k := k) (c := c) (δ := x) q h (by simp [mul_pow, d]) b

theorem isNilpotent_branch_sub (q : p.Prime) (h : IsNilpotent (p : A)) (d : IsNilpotent ((c - c ^ p) * δ)) :
    IsNilpotent (branch p n a k c δ - (k - c * a)) :=
  (Ideal.span_le (I := nilradical A)).2 (Set.pair_subset h d) (branch_sub_mem_span q)

theorem isNilpotent_component_sub (q : p.Prime) (h : IsNilpotent (p : A)) (d : IsNilpotent (c - c ^ p)) : IsNilpotent (component p n k c x - k) := by
  simpa [component_eq_branch] using isNilpotent_branch_sub (n := n) (a := 0) (k := k) q h ((Commute.all _ x).isNilpotent_mul_right d)

theorem natDegree_component_pow (d : (c - c ^ p) ^ m = 0) (i : ℕ) : (component p n k (C c) X ^ i).natDegree ≤ m := by
  have : component p n k (C c) X ^ i = (lift p n X k ^ i : A[X]).comp (C (c - c ^ p) * X) := by
    rw [← coe_compRingHom_apply, map_pow, map_lift]; simp [component]
  rw [this, natDegree_le_iff_coeff_eq_zero]
  exact fun j l => by rw [comp_C_mul_X_coeff, pow_eq_zero_of_le l.le d, mul_zero]

theorem component_eq (q : p.Prime) (h : (p : A) ^ D = 0) (d : ((c - c ^ p) * δ) ^ e = 0) (d' : (c - c ^ p) ^ m = 0) {n'} (b : D + e ≤ n)
    (b' : D + m ≤ n') {s k' : ℤ} (o : IsNilpotent (c - s)) (l : (p : ℤ) ∣ k + s * a - k') : component p n' k c (a + δ) = branch p n a k' c δ := by
  refine root_unique q ⟨D, h⟩ ?_ (by rw [component_root q h d' b', branch_root q h d b])
  obtain ⟨u, l⟩ := l
  have l := congr(($l : A))
  push_cast at l
  have i : component p n' k c (a + δ) - k ∈ nilradical A := isNilpotent_component_sub q ⟨D, h⟩ ⟨m, d'⟩
  have j : branch p n a k' c δ - (k' - c * a) ∈ nilradical A := isNilpotent_branch_sub q ⟨D, h⟩ ⟨e, d⟩
  rw [← mem_nilradical]
  convert add_mem (add_mem (sub_mem i j) ((nilradical A).mul_mem_right (a : A) o)) ((nilradical A).mul_mem_right u (a := (p : A)) ⟨D, h⟩) using 1
  linear_combination l

theorem eq_zero_of_slopes {I : Type*} {S : Finset I} {s : I → A} (h : IsNilpotent (∏ i ∈ S, s i)) (l : ∀ i ∈ S, ∀ n : ℕ, s i ^ n ∣ x)
    (d : (S : Set I).Pairwise fun i j => IsCoprime (s i) (s j)) : x = 0 := by
  obtain ⟨n, h⟩ := h
  rw [← zero_dvd_iff, ← h, ← Finset.prod_pow]
  exact Finset.prod_dvd_of_coprime (d.mono' fun _ _ h => h.pow) fun i m => l i m n

end Grand.Mirror
