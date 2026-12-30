import Mathlib

open Finset

namespace GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence

theorem le_prod_of_telescoping (r : ℕ) (a ρ : Fin r → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (h1 : ∀ (i : Fin r) (h : i.val + 1 < r), a i = ρ i * a ⟨i.val + 1, h⟩) (h2 : ∀ i : Fin r, ¬ i.val + 1 < r → a i = ρ i) (j : Fin r) :
    a j ≤ ∏ i, (1 + ρ i) := by
  have key : ∀ (k : ℕ) (j : Fin r), j.val + k + 1 = r → a j ≤ ∏ i ∈ univ.filter (j ≤ ·), (1 + ρ i) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [h2 j (by omega)]
      have : univ.filter (j ≤ ·) = {j} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h; apply Fin.ext; have : j.val ≤ i.val := h; omega
        · rintro rfl; exact le_rfl
      rw [this, prod_singleton]; linarith
    | succ k ih =>
      intro j hj
      have hlt : j.val + 1 < r := by omega
      have := ih ⟨j.val + 1, hlt⟩ (by simp only; omega)
      have e : univ.filter (j ≤ ·) = insert j (univ.filter ((⟨j.val + 1, hlt⟩ : Fin r) ≤ ·)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      rw [e, prod_insert (by simp [Fin.le_def]), h1 j hlt]
      have p0 : 0 ≤ ∏ i ∈ univ.filter ((⟨j.val + 1, hlt⟩ : Fin r) ≤ ·), (1 + ρ i) := prod_nonneg fun i _ => by linarith [hρ i]
      calc ρ j * a ⟨j.val + 1, hlt⟩ ≤ ρ j * _ := mul_le_mul_of_nonneg_left this (hρ j)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p0
  refine (key (r - 1 - j.val) j (by omega)).trans ?_
  rw [prod_filter]
  refine prod_le_prod₀ (fun i _ => by split_ifs <;> linarith [hρ i]) fun i _ => ?_
  split_ifs <;> linarith [hρ i]

theorem hg1 (d : ℕ) (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) : max a a⁻¹ ≤ (1 + a) ^ (d + 1) * (a ^ d)⁻¹ := by
  have hp : 0 < a ^ d := pow_pos ha d
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  rcases le_total a a⁻¹ with h | h
  · rw [max_eq_right h]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have : a⁻¹ * a ^ (e + 1) = a ^ e := by rw [pow_succ]; field_simp
    rw [this]
    calc a ^ e ≤ (1 + a) ^ e := pow_le_pow_left₀ ha.le (by linarith) e
      _ ≤ (1 + a) ^ (e + 1 + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  · rw [max_eq_left h, ← pow_succ']
    exact pow_le_pow_left₀ ha.le (by linarith) _

theorem fin_bound (r c N₀ d : ℕ) (hd : 1 ≤ d) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (X K Q : ℝ) (hX : 0 ≤ X) (hK : 0 ≤ K) (hQ1 : 1 ≤ Q)
    (hQ : ∀ j, a j ≤ Q) (h : X * Q ^ (r * (N₀ + (d + 1) * c)) ≤ K * (∏ i, max (a i) (a i)⁻¹) ^ c) :
    X ≤ K * 2 ^ (r * (N₀ + (d + 1) * c)) * ∏ i, (((a i) ^ d)⁻¹ ^ c * ((1 + a i) ^ N₀)⁻¹) := by
  set N' := N₀ + (d + 1) * c with hN'
  have p1 : ∏ i, (1 + a i) ≤ (2 * Q) ^ r := by
    calc ∏ i, (1 + a i) ≤ ∏ _i : Fin r, (2 * Q) := prod_le_prod₀ (fun i _ => by linarith [ha i]) fun i _ => by linarith [hQ i]
      _ = _ := by simp
  have p0 : 0 < ∏ i, (1 + a i) := prod_pos fun i _ => by linarith [ha i]
  have p2 : (∏ i, (1 + a i)) ^ N' ≤ 2 ^ (r * N') * Q ^ (r * N') := by
    rw [← mul_pow, pow_mul]; exact pow_le_pow_left₀ p0.le p1 _
  have p3 : (∏ i, max (a i) (a i)⁻¹) ^ c ≤ ∏ i, ((1 + a i) ^ ((d + 1) * c) * ((a i) ^ d)⁻¹ ^ c) := by
    rw [← prod_pow]
    refine prod_le_prod₀ (fun i _ => by have := ha i; positivity) fun i _ => ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by have := ha i; positivity) (hg1 d hd _ (ha i)) _
  have p4 : X * (∏ i, (1 + a i)) ^ N' ≤ K * 2 ^ (r * N') * ∏ i, ((1 + a i) ^ ((d + 1) * c) * ((a i) ^ d)⁻¹ ^ c) := by
    calc X * (∏ i, (1 + a i)) ^ N' ≤ X * (2 ^ (r * N') * Q ^ (r * N')) := mul_le_mul_of_nonneg_left p2 hX
      _ = 2 ^ (r * N') * (X * Q ^ (r * N')) := by ring
      _ ≤ 2 ^ (r * N') * (K * (∏ i, max (a i) (a i)⁻¹) ^ c) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 2 ^ (r * N') * (K * ∏ i, ((1 + a i) ^ ((d + 1) * c) * ((a i) ^ d)⁻¹ ^ c)) := by gcongr
      _ = _ := by ring
  have p5 : (∏ i, ((1 + a i) ^ ((d + 1) * c) * ((a i) ^ d)⁻¹ ^ c)) = (∏ i, (((a i) ^ d)⁻¹ ^ c * ((1 + a i) ^ N₀)⁻¹)) * (∏ i, (1 + a i)) ^ N' := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have : (1 + a i) ≠ 0 := by linarith [ha i]
    rw [hN', pow_add]; field_simp
  rw [p5, ← mul_assoc] at p4
  exact le_of_mul_le_mul_right p4 (pow_pos p0 _)

end GeneralLinearForms.Proofs₂.WhittakerIntegralConvergence
