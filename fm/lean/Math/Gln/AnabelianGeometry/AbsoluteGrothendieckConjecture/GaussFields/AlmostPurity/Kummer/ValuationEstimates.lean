import Mathlib

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial

section Val

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

theorem add_le_addValuation_mul_withTop {x y : N} {a b : WithTop ℝ} (ha : a ≤ v x) (hb : b ≤ v y) :
    a + b ≤ v (x * y) := by
  rw [v.map_mul]; exact add_le_add ha hb

theorem coe_add_le_addValuation_mul {x y : N} {a b : ℝ} (ha : (a : WithTop ℝ) ≤ v x)
    (hb : (b : WithTop ℝ) ≤ v y) : ((a + b : ℝ) : WithTop ℝ) ≤ v (x * y) := by
  rw [WithTop.coe_add]; exact add_le_addValuation_mul_withTop v ha hb

theorem le_addValuation_add {x y : N} {a : WithTop ℝ} (hx : a ≤ v x) (hy : a ≤ v y) :
    a ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem le_addValuation_sub {x y : N} {a : WithTop ℝ} (hx : a ≤ v x) (hy : a ≤ v y) :
    a ≤ v (x - y) :=
  le_trans (le_min hx hy) (v.map_sub x y)

theorem le_addValuation_neg {x : N} {a : WithTop ℝ} (hx : a ≤ v x) : a ≤ v (-x) := by
  rwa [v.map_neg]

theorem le_addValuation_sum {ι : Type*} (s : Finset ι) (f : ι → N) {a : WithTop ℝ}
    (h : ∀ i ∈ s, a ≤ v (f i)) : a ≤ v (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun z => a ≤ v z) (fun _ _ h1 h2 => le_addValuation_add v h1 h2)
    (by simp) h

theorem nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → N)
    (h : ∀ i ∈ s, 0 ≤ v (f i)) : 0 ≤ v (∏ i ∈ s, f i) :=
  Finset.prod_induction f (fun z => 0 ≤ v z)
    (fun _ _ h1 h2 => by simpa using add_le_addValuation_mul_withTop v h1 h2) (by simp) h

theorem nonneg_pow {x : N} (hx : 0 ≤ v x) (n : ℕ) : 0 ≤ v (x ^ n) := by
  rw [v.map_pow]; exact nsmul_nonneg hx n

theorem exists_real_addValuation_of_ne_zero {x : N} (hx : x ≠ 0) : ∃ r : ℝ, v x = (r : WithTop ℝ) := by
  have : v x ≠ ⊤ := fun h => hx ((v.top_iff).mp h)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp this
  exact ⟨r, hr.symm⟩

theorem ne_zero_of_val {x : N} {r : ℝ} (hx : v x = (r : WithTop ℝ)) : x ≠ 0 := by
  intro h; rw [h, AddValuation.map_zero] at hx; exact WithTop.top_ne_coe hx

theorem addValuation_pow_eq_coe {x : N} {r : ℝ} (hx : v x = (r : WithTop ℝ)) (n : ℕ) :
    v (x ^ n) = ((n * r : ℝ) : WithTop ℝ) := by
  rw [v.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]

theorem addValuation_mul_eq_coe {x y : N} {r s : ℝ} (hx : v x = (r : WithTop ℝ))
    (hy : v y = (s : WithTop ℝ)) : v (x * y) = ((r + s : ℝ) : WithTop ℝ) := by
  rw [v.map_mul, hx, hy, WithTop.coe_add]

theorem addValuation_inv_eq_coe {x : N} {r : ℝ} (hx : v x = (r : WithTop ℝ)) :
    v x⁻¹ = ((-r : ℝ) : WithTop ℝ) := by
  have hx0 := ne_zero_of_val v hx
  obtain ⟨s, hs⟩ := exists_real_addValuation_of_ne_zero v (inv_ne_zero hx0)
  have h1 : v (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx0, v.map_one]
  rw [addValuation_mul_eq_coe v hx hs] at h1
  have : r + s = 0 := by exact_mod_cast h1
  rw [hs]; congr 1; linarith

theorem coe_sub_le_addValuation_div {x c : N} {a r : ℝ} (hx : (a : WithTop ℝ) ≤ v x)
    (hc : v c = (r : WithTop ℝ)) : ((a - r : ℝ) : WithTop ℝ) ≤ v (x / c) := by
  rw [div_eq_mul_inv]
  have := add_le_addValuation_mul_withTop v hx (le_of_eq (addValuation_inv_eq_coe v hc).symm)
  rwa [← WithTop.coe_add, ← sub_eq_add_neg] at this

theorem coe_sub_le_addValuation_of_mul {x c : N} {a r : ℝ} (hx : (a : WithTop ℝ) ≤ v (c * x))
    (hc : v c = (r : WithTop ℝ)) : ((a - r : ℝ) : WithTop ℝ) ≤ v x := by
  have hc0 := ne_zero_of_val v hc
  have := coe_sub_le_addValuation_div v hx hc
  rwa [mul_div_cancel_left₀ x hc0] at this

theorem nonneg_of_pow {x : N} {n : ℕ} (hn : 0 < n) (h : 0 ≤ v (x ^ n)) : 0 ≤ v x := by
  by_cases hx : x = 0
  · rw [hx, AddValuation.map_zero]; exact le_top
  obtain ⟨r, hr⟩ := exists_real_addValuation_of_ne_zero v hx
  rw [addValuation_pow_eq_coe v hr] at h
  rw [hr]
  have h' : (0 : ℝ) ≤ n * r := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact_mod_cast (nonneg_of_mul_nonneg_right (by linarith) hn' : (0:ℝ) ≤ r)

theorem val_zero_of_pow {x : N} {n : ℕ} (hn : 0 < n) (h : v (x ^ n) = 0) : v x = 0 := by
  have hx : x ≠ 0 := by
    intro h0; rw [h0, zero_pow hn.ne', AddValuation.map_zero] at h; exact WithTop.top_ne_zero h
  obtain ⟨r, hr⟩ := exists_real_addValuation_of_ne_zero v hx
  rw [addValuation_pow_eq_coe v hr] at h
  have h' : (n : ℝ) * r = 0 := by exact_mod_cast h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hr]; exact_mod_cast (mul_eq_zero.mp h').resolve_left hn'

theorem val_eq_of_close {x y : N} {r : ℝ} (hx : v x = (r : WithTop ℝ))
    (h : (r : WithTop ℝ) < v (y - x)) : v y = (r : WithTop ℝ) := by
  have : y = x + (y - x) := by ring
  rw [this, v.map_add_eq_of_lt_left (by rw [hx]; exact h), hx]

end Val

section Frob

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

theorem zero_le_addValuation_natCast (n : ℕ) : 0 ≤ v (n : N) := by
  induction n with
  | zero => simp
  | succ j ih =>
    push_cast
    exact le_addValuation_add v ih (by rw [v.map_one])

theorem choose_val (p : ℕ) [hp : Fact p.Prime] (hvp : (1 : WithTop ℝ) ≤ v (p : N))
    {m : ℕ} (h0 : m ≠ 0) (hm : m < p) : (1 : WithTop ℝ) ≤ v ((p.choose m : ℕ) : N) := by
  obtain ⟨k, hk⟩ := hp.out.dvd_choose_self h0 hm
  rw [hk, Nat.cast_mul]
  have hk0 : 0 ≤ v (k : N) := zero_le_addValuation_natCast v k
  simpa using add_le_addValuation_mul_withTop v hvp hk0

theorem one_le_addValuation_frobenius_add_sub (p : ℕ) [hp : Fact p.Prime] (hvp : (1 : WithTop ℝ) ≤ v (p : N)) {s t : N}
    (hs : 0 ≤ v s) (ht : 0 ≤ v t) : (1 : WithTop ℝ) ≤ v ((s + t) ^ p - s ^ p - t ^ p) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
  have h := add_pow s t p
  rw [hq, Finset.sum_range_succ, Finset.sum_range_succ'] at h
  have key : (s + t) ^ p - s ^ p - t ^ p = ∑ i ∈ Finset.range q,
      s ^ (i + 1) * t ^ (q + 1 - (i + 1)) * (((q + 1).choose (i + 1) : ℕ) : N) := by
    rw [hq, h]; simp
  rw [key]
  apply le_addValuation_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hc : (1 : WithTop ℝ) ≤ v (((q + 1).choose (i + 1) : ℕ) : N) := by
    rw [← hq]; exact choose_val v p hvp (Nat.succ_ne_zero i) (by omega)
  have h2 := add_le_addValuation_mul_withTop v (add_le_addValuation_mul_withTop v (nonneg_pow v hs (i + 1))
    (nonneg_pow v ht (q + 1 - (i + 1)))) hc
  simpa using h2

theorem one_le_addValuation_frobenius_neg_add (p : ℕ) [hp : Fact p.Prime] (hvp : (1 : WithTop ℝ) ≤ v (p : N)) {t : N}
    (ht : 0 ≤ v t) : (1 : WithTop ℝ) ≤ v ((-t) ^ p + t ^ p) := by
  have h := one_le_addValuation_frobenius_add_sub v p hvp (s := -t) (t := t) (by rwa [v.map_neg]) ht
  rw [neg_add_cancel, zero_pow hp.out.ne_zero] at h
  have : (0 : N) - (-t) ^ p - t ^ p = -((-t) ^ p + t ^ p) := by ring
  rwa [this, v.map_neg] at h

def isPthPowerModVal (p : ℕ) (R : Set N) (θ : ℝ) (z : N) : Prop :=
  ∃ t ∈ R, 0 ≤ v t ∧ ((θ : ℝ) : WithTop ℝ) ≤ v (z - t ^ p)

def pthPowerModValSubring (p : ℕ) [Fact p.Prime] (hvp : (1 : WithTop ℝ) ≤ v (p : N)) (R : Subring N)
    (θ : ℝ) (hθ : θ ≤ 1) : Subring N where
  carrier := {z | 0 ≤ v z ∧ isPthPowerModVal v p (R : Set N) θ z}
  zero_mem' := ⟨by simp, 0, R.zero_mem, by simp,
    by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, AddValuation.map_zero]; exact le_top⟩
  one_mem' := ⟨by simp, 1, R.one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, t1, ht1R, ht1, h1⟩ ⟨hb, t2, ht2R, ht2, h2⟩
    have hθ' : ((θ : ℝ) : WithTop ℝ) ≤ 1 := by exact_mod_cast hθ
    refine ⟨le_addValuation_add v ha hb, t1 + t2, R.add_mem ht1R ht2R, le_addValuation_add v ht1 ht2, ?_⟩
    have e : a + b - (t1 + t2) ^ p =
        (a - t1 ^ p) + (b - t2 ^ p) - ((t1 + t2) ^ p - t1 ^ p - t2 ^ p) := by ring
    rw [e]
    exact le_addValuation_sub v (le_addValuation_add v h1 h2) (le_trans hθ' (one_le_addValuation_frobenius_add_sub v p hvp ht1 ht2))
  mul_mem' := by
    rintro a b ⟨ha, t1, ht1R, ht1, h1⟩ ⟨hb, t2, ht2R, ht2, h2⟩
    refine ⟨by simpa using add_le_addValuation_mul_withTop v ha hb, t1 * t2, R.mul_mem ht1R ht2R,
      by simpa using add_le_addValuation_mul_withTop v ht1 ht2, ?_⟩
    have e : a * b - (t1 * t2) ^ p = a * (b - t2 ^ p) + t2 ^ p * (a - t1 ^ p) := by ring
    rw [e]
    exact le_addValuation_add v (by simpa using add_le_addValuation_mul_withTop v ha h2)
      (by simpa using add_le_addValuation_mul_withTop v (nonneg_pow v ht2 p) h1)
  neg_mem' := by
    rintro a ⟨ha, t, htR, ht, h⟩
    have hθ' : ((θ : ℝ) : WithTop ℝ) ≤ 1 := by exact_mod_cast hθ
    refine ⟨by rwa [v.map_neg], -t, R.neg_mem htR, by rwa [v.map_neg], ?_⟩
    have e2 : -a - (-t) ^ p = -(a - t ^ p) - ((-t) ^ p + t ^ p) := by ring
    rw [e2]
    exact le_addValuation_sub v (le_addValuation_neg v h) (le_trans hθ' (one_le_addValuation_frobenius_neg_add v p hvp ht))

end Frob

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
