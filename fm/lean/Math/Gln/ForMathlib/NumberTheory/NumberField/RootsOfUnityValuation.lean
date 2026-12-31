import Gln.ForMathlib.NumberTheory.NumberField.Valuations

noncomputable section
namespace AlgebraicNumberTheory
open scoped Classical

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (V : Valuation F Γ)

theorem valuation_mul_lt_one {a b : F} (ha : V a ≤ 1) (hb : V b < 1) : V (a * b) < 1 := by
  rw [map_mul]
  calc V a * V b ≤ 1 * V b := by gcongr
    _ < 1 := by simpa using hb

theorem valuation_pow_sub_pow_lt_one {a b : F} (ha : V a ≤ 1) (hb : V b ≤ 1) (h : V (a - b) < 1) (k : ℕ) :
    V (a ^ k - b ^ k) < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + b * (a ^ k - b ^ k) := by ring
    rw [this]
    refine V.map_add_lt (valuation_mul_lt_one V ?_ h) (valuation_mul_lt_one V hb ih)
    rw [map_pow]; exact pow_le_one₀ zero_le ha

theorem valuation_eq_one_of_pow_eq_one {n : ℕ} (hn : 0 < n) {η : F} (h : η ^ n = 1) : V η = 1 := by
  have : V η ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 this

theorem eq_one_of_pow_eq_one_of_valuation_sub_lt {n : ℕ} (hn : 0 < n) (hV : V (n : F) = 1) {η : F} (h : η ^ n = 1)
    (h1 : V (η - 1) < 1) : η = 1 := by
  by_contra hne
  have hs : ∑ i ∈ Finset.range n, η ^ i = 0 := by
    have := mul_geom_sum η n
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h2 : ∑ i ∈ Finset.range n, (η ^ i - 1 ^ i) = -(n : F) := by
    simp [Finset.sum_sub_distrib, hs]
  have h3 : V (∑ i ∈ Finset.range n, (η ^ i - 1 ^ i)) < 1 :=
    V.map_sum_lt one_ne_zero fun i _ => valuation_pow_sub_pow_lt_one V (valuation_eq_one_of_pow_eq_one V hn h).le (by simp) h1 i
  rw [h2, V.map_neg, hV] at h3
  exact lt_irrefl _ h3

theorem eq_of_pow_eq_one_of_valuation_sub_lt {n : ℕ} (hn : 0 < n) (hV : V (n : F) = 1) {η η' : F} (h : η ^ n = 1) (h' : η' ^ n = 1)
    (h1 : V (η - η') < 1) : η = η' := by
  have h0 : η' ≠ 0 := by rintro rfl; simp [hn.ne'] at h'
  have : η / η' = 1 := by
    refine eq_one_of_pow_eq_one_of_valuation_sub_lt V hn hV (by rw [div_pow, h, h', div_one]) ?_
    have : η / η' - 1 = (η - η') / η' := by field_simp
    rw [this, map_div₀, valuation_eq_one_of_pow_eq_one V hn h', div_one]; exact h1
  exact (div_eq_one_iff_eq h0).1 this

theorem exists_pow_eq_one_valuation_sub_lt {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : IsPrimitiveRoot ζ n) {y : F}
    (h : V (y ^ n - 1) < 1) : ∃ η : F, η ^ n = 1 ∧ V (y - η) < 1 := by
  have h1 := congrArg (Polynomial.eval y) (X_pow_sub_C_eq_prod hζ hn (one_pow n))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one] at h1
  by_contra hc
  push Not at hc
  rw [h1, map_prod] at h
  refine absurd h (not_lt.2 ?_)
  refine Finset.one_le_prod'' fun i => hc _ ?_
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

open Polynomial

lemma prod_erase_nthRootsFinset_sub {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : IsPrimitiveRoot ζ n) {r : F}
    (hr : r ∈ nthRootsFinset n (1 : F)) :
    ∏ s ∈ (nthRootsFinset n (1 : F)).erase r, (r - s) = (n : F) * r ^ (n - 1) := by
  have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := (id : F → F)) hr
  have h' : Lagrange.nodal (nthRootsFinset n (1 : F)) id = X ^ n - 1 := by
    rw [Lagrange.nodal_eq, X_pow_sub_one_eq_prod hn hζ]; rfl
  rw [h'] at h
  simpa [Lagrange.eval_nodal, derivative_X_pow] using h.symm

lemma exists_pow_eq_one_valuation_sub_mul_eq (w : Valuation F (WithZero (Multiplicative ℤ))) {n : ℕ} (hn : 0 < n) {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (x : F) (B : WithZero (Multiplicative ℤ))
    (hB : ∀ r s : F, r ^ n = 1 → s ^ n = 1 → r ≠ s → B ≤ w (r - s))
    (h1 : w (x ^ n - 1) < B ^ n) :
    ∃ r : F, r ^ n = 1 ∧ w (x - r) < B ∧ w (x - r) * w (n : F) = w (x ^ n - 1) := by
  set S := nthRootsFinset n (1 : F)
  have hprod : x ^ n - 1 = ∏ s ∈ S, (x - s) := by
    have h := congr_arg (Polynomial.eval x) (X_pow_sub_one_eq_prod hn hζ)
    simpa [eval_prod] using h
  obtain ⟨r, hr, hmin⟩ := S.exists_min_image (fun s => w (x - s))
    ⟨1, (mem_nthRootsFinset hn 1).2 (one_pow n)⟩
  have hle : w (x - r) ^ n ≤ w (x ^ n - 1) := by
    rw [hprod, map_prod, ← hζ.card_nthRootsFinset, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun s hs => hmin s hs
  have hlt : w (x - r) < B := lt_of_pow_lt_pow_left₀ n zero_le (hle.trans_lt h1)
  refine ⟨r, (mem_nthRootsFinset hn 1).1 hr, hlt, ?_⟩
  have hrest : ∀ s ∈ S.erase r, w (x - s) = w (r - s) := by
    intro s hs
    rw [Finset.mem_erase] at hs
    have h := hlt.trans_le (hB r s ((mem_nthRootsFinset hn 1).1 hr) ((mem_nthRootsFinset hn 1).1 hs.2) (Ne.symm hs.1))
    rw [show x - s = (r - s) + (x - r) by ring]
    exact w.map_add_eq_of_lt_left h
  rw [hprod, map_prod, ← Finset.mul_prod_erase S _ hr, Finset.prod_congr rfl hrest, ← map_prod,
    prod_erase_nthRootsFinset_sub hn hζ hr, map_mul, map_pow, valuation_eq_one_of_pow_eq_one w hn ((mem_nthRootsFinset hn 1).1 hr), one_pow, mul_one]

lemma exists_exp_neg_le_valuation_sub_roots (w : Valuation F (WithZero (Multiplicative ℤ))) {n : ℕ} (hn : 0 < n) :
    ∃ D : ℕ, ∀ r s : F, r ^ n = 1 → s ^ n = 1 → r ≠ s → WithZero.exp (-(D : ℤ)) ≤ w (r - s) := by
  obtain ⟨D, hD⟩ := exists_forall_exp_neg_le (nthRootsFinset n (1 : F) ×ˢ nthRootsFinset n (1 : F))
    (fun p => w (p.1 - p.2))
  exact ⟨D, fun r s hr hs hne => hD (r, s)
    (Finset.mem_product.2 ⟨(mem_nthRootsFinset hn 1).2 hr, (mem_nthRootsFinset hn 1).2 hs⟩)
    (by simpa [sub_eq_zero] using hne)⟩

end AlgebraicNumberTheory
