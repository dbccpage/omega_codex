import Mathlib

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.F.DiagonalTraceField

variable {n : ℕ} {k : Type} [Field k]

theorem exists_diag {Q : ℕ} (hQ : Q ≠ 0) (hn : 3 ≤ n) (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (haq : a ^ Q = a) (hbq : b ^ Q = b) :
    ∃ d : GL (Fin n) k, (∀ i j, d.val i j ^ Q = d.val i j) ∧ d.val.det = 1 ∧
      d.val.trace = ((n - 3 : ℕ) : k) + (a + b + (a * b)⁻¹) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  set c : k := (a * b)⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero ha hb)
  have hcq : c ^ Q = c := by rw [hcdef, inv_pow, mul_pow, haq, hbq]
  let v : Fin n → k := fun j =>
    (if j = i0 then a else 1) * (if j = i1 then b else 1) * (if j = i2 then c else 1)
  have hv : ∀ j, v j ≠ 0 := by
    intro j
    simp only [v]
    split_ifs <;> simp [ha, hb, hc]
  have hvq : ∀ j, v j ^ Q = v j := by
    intro j
    simp only [v]
    split_ifs <;> simp [mul_pow, haq, hbq, hcq]
  let d : GL (Fin n) k := ⟨Matrix.diagonal v, Matrix.diagonal (fun j => (v j)⁻¹),
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext j; exact mul_inv_cancel₀ (hv j),
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext j; exact inv_mul_cancel₀ (hv j)⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i j
    show (Matrix.diagonal v i j) ^ Q = Matrix.diagonal v i j
    by_cases e : i = j
    · subst e
      simp only [Matrix.diagonal_apply_eq]
      exact hvq i
    · simp [Matrix.diagonal_apply_ne _ e, hQ]
  · show (Matrix.diagonal v).det = 1
    rw [Matrix.det_diagonal]
    simp only [v, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    exact mul_inv_cancel₀ (mul_ne_zero ha hb)
  · show (Matrix.diagonal v).trace = _
    have e : ∀ j, v j = 1 + (if j = i0 then a - 1 else 0) + (if j = i1 then b - 1 else 0) +
        (if j = i2 then c - 1 else 0) := by
      intro j
      by_cases e0 : j = i0
      · subst e0; simp [v, h01, h02]
      · by_cases e1 : j = i1
        · subst e1; simp [v, e0, h12]
        · by_cases e2 : j = i2
          · subst e2; simp [v, e0, e1]
          · simp [v, e0, e1, e2]
    rw [Matrix.trace_diagonal, Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Nat.cast_sub hn]
    push_cast
    ring

theorem trace3 {p f Q : ℕ} [CharP k p] (hp : p.Prime) (hQ : Q ≠ 0) (hn : 3 ≤ n)
    (h : ∀ d : GL (Fin n) k, (∀ i j, d.val i j ^ Q = d.val i j) → d.val.det = 1 →
      d.val.trace ^ p ^ f = d.val.trace) (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (haq : a ^ Q = a) (hbq : b ^ Q = b) :
    (a + b + (a * b)⁻¹) ^ p ^ f = a + b + (a * b)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, h1, h2, h3⟩ := exists_diag (n := n) hQ hn a b ha hb haq hbq
  have h4 := h d h1 h2
  rw [h3, add_pow_char_pow] at h4
  have hc : (((n - 3 : ℕ) : k)) ^ p ^ f = ((n - 3 : ℕ) : k) := by
    rw [← iterateFrobenius_def p, map_natCast]
  rw [hc] at h4
  exact add_left_cancel h4

theorem fix_of {p f ff : ℕ} [CharP k p] (hp : p.Prime)
    (h3 : ∀ a b : k, a ≠ 0 → b ≠ 0 → a ^ p ^ ff = a → b ^ p ^ ff = b →
      (a + b + (a * b)⁻¹) ^ p ^ f = a + b + (a * b)⁻¹)
    {c : k} (hc0 : c ≠ 0) (hc1 : 1 + c ≠ 0) (hcQ : c ^ p ^ ff = c) {a : k} (ha : a ≠ 0)
    (haq : a ^ p ^ ff = a) : a ^ p ^ f = a := by
  have : Fact p.Prime := ⟨hp⟩
  have hadd : ∀ (m : ℕ) (x y : k), (x + y) ^ p ^ m = x ^ p ^ m + y ^ p ^ m :=
    fun m x y => add_pow_char_pow x y p m
  have hinv : ∀ a : k, a ≠ 0 → a ^ p ^ ff = a → a ^ p ^ f + (a⁻¹) ^ p ^ f = a + a⁻¹ := by
    intro a ha haq
    have h := h3 a 1 ha one_ne_zero haq (one_pow _)
    rw [mul_one, hadd, hadd, one_pow] at h
    linear_combination h
  have hmul : ∀ a b : k, a ≠ 0 → b ≠ 0 → a ^ p ^ ff = a → b ^ p ^ ff = b →
      (a * b) ^ p ^ f - a * b = (a ^ p ^ f - a) + (b ^ p ^ f - b) := by
    intro a b ha hb haq hbq
    have E1 := h3 a b ha hb haq hbq
    rw [hadd, hadd] at E1
    have E2 := hinv (a * b) (mul_ne_zero ha hb) (by rw [mul_pow, haq, hbq])
    linear_combination E2 - E1
  have hc1q : (1 + c) ^ p ^ ff = 1 + c := by rw [hadd, one_pow, hcQ]
  have e1 := hmul a (1 + c) ha hc1 haq hc1q
  have e2 := hmul a c ha hc0 haq hcQ
  have hA : (a * (1 + c)) ^ p ^ f = a ^ p ^ f + (a * c) ^ p ^ f := by
    rw [mul_add, mul_one, hadd]
  have hB : (1 + c) ^ p ^ f = 1 + c ^ p ^ f := by rw [hadd, one_pow]
  rw [hA, hB] at e1
  linear_combination e1 - e2

theorem prim [IsAlgClosed k] {p ff : ℕ} [CharP k p] (hp : p.Prime) (hff : ff ≠ 0) (h23 : 23 ≤ p ^ ff) :
    ∃ g : k, IsPrimitiveRoot g (p ^ ff - 1) ∧ g ≠ 0 ∧ g ^ p ^ ff = g ∧ 1 + g ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set N := p ^ ff - 1 with hN
  have hNq : N + 1 = p ^ ff := by omega
  have hNk : NeZero (N : k) := by
    refine ⟨fun e => ?_⟩
    have e1 : ((N + 1 : ℕ) : k) = 1 := by push_cast; rw [e, zero_add]
    rw [hNq, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hff, eq_comm] at e1
    exact one_ne_zero e1
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  obtain ⟨g, hg⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  refine ⟨g, hg, hg.ne_zero hN0, by rw [← hNq, pow_succ, hg.pow_eq_one, one_mul], fun e => ?_⟩
  have e1 : g = -1 := by linear_combination e
  have e2 : g ^ 2 = 1 := by rw [e1]; ring
  have := Nat.le_of_dvd (by norm_num) (hg.dvd_of_pow_eq_one _ e2)
  omega

theorem dvd_of_trace_frobenius_fixed [IsAlgClosed k] {p f ff : ℕ} [CharP k p] (hp : p.Prime) (hff : ff ≠ 0)
    (h23 : 23 ≤ p ^ ff) (hn : 3 ≤ n)
    (h : ∀ d : GL (Fin n) k, (∀ i j, d.val i j ^ p ^ ff = d.val i j) → d.val.det = 1 →
      d.val.trace ^ p ^ f = d.val.trace) : ff ∣ f := by
  obtain ⟨g, hg, hg0, hgQ, hg1⟩ := prim (k := k) hp hff h23
  have hfix : g ^ p ^ f = g := fix_of hp (trace3 hp (by omega) hn h) hg0 hg1 hgQ hg0 hgQ
  have hgm : ∀ m : ℕ, g ^ (p ^ ff) ^ m = g := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, hgQ]
  have hr : g ^ p ^ (f % ff) = g := by
    have e : p ^ f = (p ^ ff) ^ (f / ff) * p ^ (f % ff) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e, pow_mul, hgm] at hfix
    exact hfix
  by_contra hd
  have hr0 : f % ff ≠ 0 := fun e => hd (Nat.dvd_of_mod_eq_zero e)
  have hlt : f % ff < ff := Nat.mod_lt _ (by omega)
  have h1 : 1 < p ^ (f % ff) := Nat.one_lt_pow hr0 hp.one_lt
  have h2 : p ^ (f % ff) < p ^ ff := Nat.pow_lt_pow_right hp.one_lt hlt
  have h3 : g ^ (p ^ (f % ff) - 1) = 1 := by
    have : g ^ (p ^ (f % ff) - 1) * g = 1 * g := by
      rw [← pow_succ, one_mul, Nat.sub_add_cancel h1.le]; exact hr
    exact mul_right_cancel₀ hg0 this
  have := Nat.le_of_dvd (by omega) (hg.dvd_of_pow_eq_one _ h3)
  omega

end DworkFamily.F.DiagonalTraceField
