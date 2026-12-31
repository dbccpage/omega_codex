import Mathlib

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Polynomial Finset

theorem exists_one_add_pow_prime_eq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (a : R) :
    ∃ q, (1 + a) ^ p = 1 + a ^ p + p * a + p * a ^ 2 * q := by
  have h1 : 1 ∈ Ioo 0 p := by simpa using hp.one_lt
  have h := add_pow_prime_eq hp a 1
  rw [← Finset.add_sum_erase _ _ h1] at h
  obtain ⟨q, hq⟩ : a ∣ ∑ k ∈ (Ioo 0 p).erase 1, a ^ (k - 1) * 1 ^ (p - k - 1) * ((p.choose k / p : ℕ) : R) := by
    refine Finset.dvd_sum fun k hk => ?_
    have : k - 1 ≠ 0 := by simp at hk; omega
    exact ((dvd_pow_self a this).mul_right _).mul_right _
  rw [hq] at h
  refine ⟨q, ?_⟩
  rw [add_comm 1 a, h]
  simp [Nat.div_self hp.pos]
  ring

theorem exists_one_add_mul_pow_prime_pow_eq₂ {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) {l : R} (hl : (1 + l) ^ p = 1) (w : R) (m : ℕ) :
    ∃ q, (1 + l * w) ^ p ^ (m + 1) = 1 - p ^ (m + 1) * l * (w ^ p - w + l * q) := by
  induction m with
  | zero =>
    obtain ⟨q₀, h₀⟩ := exists_one_add_pow_prime_eq hp l
    obtain ⟨q, h⟩ := exists_one_add_pow_prime_eq hp (l * w)
    refine ⟨w ^ p * q₀ - w ^ 2 * q, ?_⟩
    rw [hl] at h₀
    rw [zero_add, pow_one, h, mul_pow]
    linear_combination (-w ^ p) * h₀
  | succ m ih =>
    obtain ⟨q, h⟩ := ih
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    set t := w ^ (n + 2) - w + l * q with ht
    set P : R := ((n + 2 : ℕ) : R)
    obtain ⟨q', h'⟩ := exists_one_add_pow_prime_eq hp (-(P ^ (m + 1) * l * t))
    refine ⟨q - P ^ m * t ^ 2 * (-(P ^ (m + 1) * l * t)) ^ n - P ^ (m + 1) * t ^ 2 * q', ?_⟩
    rw [pow_succ _ (m + 1), pow_mul, h, sub_eq_add_neg, h', pow_add _ n 2]
    generalize (-(P ^ (m + 1) * l * t)) ^ n = Z
    rw [show w ^ (n + 2) - w = t - l * q by rw [ht]; ring]
    ring

private def HasSecondOrderExpansion {R : Type*} [CommRing R] (r A s t : R) : Prop :=
  ∃ h q, A = 1 + r * s + r ^ 2 * h + r ^ 3 * q ∧ 2 * h = s ^ 2 - t

private theorem ex_mul {R : Type*} [CommRing R] {r A s t A' s' t' : R} (h : HasSecondOrderExpansion r A s t) (h' : HasSecondOrderExpansion r A' s' t') :
    HasSecondOrderExpansion r (A * A') (s + s') (t + t') := by
  obtain ⟨a, q, rfl, h⟩ := h
  obtain ⟨a', q', rfl, h'⟩ := h'
  exact ⟨a + a' + s * s', q' + s * (a' + r * q') + a * (s' + r * a' + r ^ 2 * q') + q * (1 + r * s' + r ^ 2 * a' + r ^ 3 * q'),
    by ring, by linear_combination h + h'⟩

private theorem ex_zpow {R : Type*} [CommRing R] {r β : R} {b : Rˣ} (hb : (b : R) = 1 + r * β) (e : ℤ) :
    HasSecondOrderExpansion r ((b ^ e : Rˣ) : R) (e * β) (e * β ^ 2) := by
  have h1 : HasSecondOrderExpansion r b β (β ^ 2) := ⟨0, 0, by rw [hb]; ring, by ring⟩
  have h2 : HasSecondOrderExpansion r (b⁻¹ : Rˣ) (-β) (-β ^ 2) := by
    refine ⟨β ^ 2, -β ^ 3 * (b⁻¹ : Rˣ), ?_, by ring⟩
    have := b.mul_inv
    rw [hb] at this
    linear_combination (1 - r * β + r ^ 2 * β ^ 2) * this
  induction e using Int.induction_on with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ i ih =>
    have := ex_mul ih h1
    rw [zpow_add_one, Units.val_mul]
    convert this using 1 <;> push_cast <;> ring
  | pred i ih =>
    have := ex_mul ih h2
    rw [zpow_sub_one, Units.val_mul]
    convert this using 1 <;> push_cast <;> ring

theorem prod_zpow_second_order_expansion {R ι : Type*} [CommRing R] (S : Finset ι) {r : R} {β : ι → R} {b : ι → Rˣ} (hb : ∀ i, (b i : R) = 1 + r * β i) (e : ι → ℤ) :
    ∃ h q, ((∏ i ∈ S, b i ^ e i : Rˣ) : R) = 1 + r * (∑ i ∈ S, e i * β i) + r ^ 2 * h + r ^ 3 * q ∧
      2 * h = (∑ i ∈ S, e i * β i) ^ 2 - ∑ i ∈ S, e i * β i ^ 2 := by
  classical
  change HasSecondOrderExpansion r _ _ _
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi, Units.val_mul]
    exact ex_mul (ex_zpow (hb i) _) ih

theorem sum_div_sq_ne_zero_of_simple_zeros {K : Type*} [Field K] [CharZero K] {N : ℕ} (c : Fin (N + 2) ↪ K) (e : Fin (N + 2) → ℤ) (z : Fin (N + 1) ↪ K)
    (he : e ≠ 0) (hz : ∀ j, z j ∉ Set.range c ∧ ∑ i, e i / (z j - c i) = 0) : ∑ i, e i / (z 0 - c i) ^ 2 ≠ 0 := by
  classical
  intro h0
  have hne : ∀ j i, z j - c i ≠ 0 := fun j i h => (hz j).1 ⟨i, (sub_eq_zero.1 h).symm⟩
  set a : Fin (N + 2) → K := fun i => e i / (z 0 - c i) with ha
  have h1 : ∀ j, ∑ i, a i / (z j - c i) = 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [← h0]
      exact sum_congr rfl fun i _ => by rw [ha, div_div, sq]
    · have hd : z 0 - z j ≠ 0 := fun h => hj (z.injective (sub_eq_zero.1 h)).symm
      apply mul_left_cancel₀ hd
      rw [mul_sum, mul_zero, ← sub_self (0 : K)]
      nth_rewrite 1 [← (hz j).2]
      rw [← (hz 0).2, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have := hne j i
      have := hne 0 i
      simp only [ha]
      field_simp
      ring
  set P : K[X] := ∑ i, C (a i) * Lagrange.nodal (univ.erase i) c with hP
  have hdeg : P.degree < (N + 1 : ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    have hnd : ∀ i, (Lagrange.nodal (univ.erase i) c).natDegree = N + 1 := fun i => by
      rw [Lagrange.natDegree_nodal]; simp
    rw [hP, finset_sum_coeff]
    simp only [coeff_C_mul]
    rcases hn.eq_or_lt with rfl | hn
    · rw [← (hz 0).2]
      refine sum_congr rfl fun i _ => ?_
      have := (Lagrange.nodal_monic (s := univ.erase i) (v := c)).coeff_natDegree
      rw [hnd] at this
      rw [this, mul_one]
    · exact sum_eq_zero fun i _ => by rw [coeff_eq_zero_of_natDegree_lt (by rw [hnd]; exact hn), mul_zero]
  have hP0 : P = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ (v := z) z.injective.injOn (by simpa using hdeg) fun j _ => ?_
    have := congrArg (· * ∏ i, (z j - c i)) (h1 j)
    simp only [zero_mul, sum_mul] at this
    rw [← this, hP, eval_finset_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, Lagrange.eval_nodal, ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc, div_mul_cancel₀ _ (hne j i)]
  apply he
  funext i
  have h2 := congrArg (eval (c i)) hP0
  rw [hP, eval_finset_sum, sum_eq_single i, eval_mul, eval_C, Lagrange.eval_nodal, eval_zero] at h2
  · have h3 : ∏ j ∈ univ.erase i, (c i - c j) ≠ 0 :=
      prod_ne_zero_iff.2 fun j hj h => (mem_erase.1 hj).1 (c.injective (sub_eq_zero.1 h)).symm
    have h4 := (mul_eq_zero.1 h2).resolve_right h3
    simpa [ha, hne 0 i] using h4
  · intro j _ hj
    rw [eval_mul, Lagrange.eval_nodal_at_node (by simpa using hj.symm), mul_zero]
  · simp

end ProPGrothendieck.AbsoluteGenusZero.N
