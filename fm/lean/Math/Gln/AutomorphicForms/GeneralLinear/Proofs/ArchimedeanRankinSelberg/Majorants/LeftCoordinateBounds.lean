import Mathlib

open Finset

namespace GeneralLinearForms.Proofs₂.LeftMajorant

theorem coord (c₁ K₀ Nt N₁ d : ℕ) (hd : 1 ≤ d) (u e : ℝ) (hu : 0 < u)
    (h1 : (c₁ : ℝ) - N₁ ≤ d * e) (h2 : e ≤ -((c₁ + K₀ + Nt : ℕ) : ℝ)) :
    (max u u⁻¹) ^ c₁ * (1 + u) ^ K₀ * (min 1 u) ^ N₁ * ((u ^ d) ^ e) ≤ 2 ^ (c₁ + K₀ + Nt) * ((1 + u) ^ Nt)⁻¹ := by
  have hp : (0 : ℝ) < (1 + u) ^ Nt := by positivity
  rw [le_mul_inv_iff₀ hp]
  have he : (u ^ d) ^ e = u ^ ((d : ℝ) * e) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  rw [he]
  rcases le_total u 1 with h | h
  · have hi : 1 ≤ u⁻¹ := (one_le_inv₀ hu).2 h
    rw [max_eq_right (h.trans hi), min_eq_right h]
    have e1 : u⁻¹ ^ c₁ * u ^ N₁ * u ^ ((d : ℝ) * e) = u ^ (-(c₁ : ℝ) + N₁ + d * e) := by
      rw [Real.rpow_add hu, Real.rpow_add hu, Real.rpow_neg hu.le, Real.rpow_natCast, Real.rpow_natCast, inv_pow]
    have e2 : u ^ (-(c₁ : ℝ) + N₁ + d * e) ≤ 1 := Real.rpow_le_one hu.le h (by linarith)
    have e3 : (1 + u) ^ (K₀ + Nt) ≤ (2 : ℝ) ^ (K₀ + Nt) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have e4 : (2 : ℝ) ^ (K₀ + Nt) ≤ 2 ^ (c₁ + K₀ + Nt) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc u⁻¹ ^ c₁ * (1 + u) ^ K₀ * u ^ N₁ * u ^ ((d : ℝ) * e) * (1 + u) ^ Nt
        = (u⁻¹ ^ c₁ * u ^ N₁ * u ^ ((d : ℝ) * e)) * (1 + u) ^ (K₀ + Nt) := by rw [pow_add]; ring
      _ ≤ 1 * (2 : ℝ) ^ (K₀ + Nt) := by
          rw [e1]; exact mul_le_mul e2 e3 (by positivity) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact e4
  · have hi : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    rw [max_eq_left (hi.trans h), min_eq_left h, one_pow, mul_one]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hE : (0 : ℝ) ≤ ((c₁ + K₀ + Nt : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 : u ^ ((d : ℝ) * e) ≤ (u ^ (c₁ + K₀ + Nt))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hu.le]
      refine Real.rpow_le_rpow_of_exponent_le h ?_
      nlinarith
    have e2 : u ^ c₁ ≤ (1 + u) ^ c₁ := pow_le_pow_left₀ hu.le (by linarith) _
    have hq : (0 : ℝ) < u ^ (c₁ + K₀ + Nt) := by positivity
    calc u ^ c₁ * (1 + u) ^ K₀ * u ^ ((d : ℝ) * e) * (1 + u) ^ Nt
        ≤ (1 + u) ^ c₁ * (1 + u) ^ K₀ * (u ^ (c₁ + K₀ + Nt))⁻¹ * (1 + u) ^ Nt := by gcongr
      _ = ((1 + u) / u) ^ (c₁ + K₀ + Nt) := by rw [div_pow, pow_add, pow_add, div_eq_mul_inv]; ring
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_iff₀ hu]; linarith

theorem chain (r : ℕ) (u ρ : Fin r → ℝ) (hu : ∀ i, 0 < u i)
    (hρ : ∀ i (h : i.val + 1 < r), ρ i = u i / u ⟨i.val + 1, h⟩) (j : Fin r) :
    (u j)⁻¹ ≤ ∏ i : Fin r, (1 + if i.val = 0 then (u i)⁻¹ else 0) * (1 + if i.val + 1 < r then ρ i else 0) := by
  set b : Fin r → ℝ := fun i => 1 + if i.val = 0 then (u i)⁻¹ else 0 with hb
  set c : Fin r → ℝ := fun i => 1 + if i.val + 1 < r then ρ i else 0 with hc
  have hi : ∀ i, 0 < (u i)⁻¹ := fun i => inv_pos.2 (hu i)
  have b1 : ∀ i, 1 ≤ b i := fun i => by
    simp only [hb]; split_ifs
    · linarith [hi i]
    · simp
  have c1 : ∀ i, 1 ≤ c i := fun i => by
    simp only [hc]; split_ifs with h
    · rw [hρ i h]; have := div_pos (hu i) (hu ⟨i.val + 1, h⟩); linarith
    · simp
  have a1 : ∀ i, 1 ≤ b i * c i := fun i => one_le_mul_of_one_le_of_one_le (b1 i) (c1 i)
  have key : ∀ k (hk : k < r), (u ⟨k, hk⟩)⁻¹ * c ⟨k, hk⟩ ≤ ∏ i ∈ univ.filter (fun i : Fin r => i.val ≤ k), b i * c i := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : univ.filter (fun i : Fin r => i.val ≤ 0) = {⟨0, hk⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [this, prod_singleton]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (c1 _))
      simp [hb]
    | succ k ih =>
      intro hk
      have hk' : k < r := by omega
      have : univ.filter (fun i : Fin r => i.val ≤ k + 1) = insert ⟨k + 1, hk⟩ (univ.filter (fun i : Fin r => i.val ≤ k)) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [this, prod_insert (by simp)]
      have e : (u ⟨k + 1, hk⟩)⁻¹ ≤ (u ⟨k, hk'⟩)⁻¹ * c ⟨k, hk'⟩ := by
        have hc' : c ⟨k, hk'⟩ = 1 + u ⟨k, hk'⟩ / u ⟨k + 1, hk⟩ := by
          simp only [hc]; rw [if_pos hk, hρ ⟨k, hk'⟩ hk]
        rw [hc', mul_add, mul_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (hu _).ne', one_mul]
        linarith [hi ⟨k, hk'⟩]
      calc (u ⟨k + 1, hk⟩)⁻¹ * c ⟨k + 1, hk⟩ ≤ (∏ i ∈ univ.filter (fun i : Fin r => i.val ≤ k), b i * c i) * c ⟨k + 1, hk⟩ :=
            mul_le_mul_of_nonneg_right (e.trans (ih hk')) (zero_le_one.trans (c1 _))
        _ ≤ (∏ i ∈ univ.filter (fun i : Fin r => i.val ≤ k), b i * c i) * (b ⟨k + 1, hk⟩ * c ⟨k + 1, hk⟩) := by
            refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => zero_le_one.trans (a1 i))
            exact le_mul_of_one_le_left (zero_le_one.trans (c1 _)) (b1 _)
        _ = _ := mul_comm _ _
  calc (u j)⁻¹ ≤ (u j)⁻¹ * c j := le_mul_of_one_le_right (hi j).le (c1 j)
    _ ≤ _ := key j.val j.isLt
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun i _ => zero_le_one.trans (a1 i)) (fun i _ _ => a1 i)

theorem inv_pow_le_prod_min_one_pow (r N₁ : ℕ) (u : Fin r → ℝ) (A : ℝ) (hA : 1 ≤ A) (hu : ∀ i, 0 < u i) (h : ∀ j, (u j)⁻¹ ≤ A) :
    (A ^ (r * N₁))⁻¹ ≤ ∏ j, (min 1 (u j)) ^ N₁ := by
  have hA0 : 0 < A := by linarith
  have : (A ^ (r * N₁))⁻¹ = ∏ _j : Fin r, (A⁻¹) ^ N₁ := by
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, inv_pow, mul_comm]
  rw [this]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  refine pow_le_pow_left₀ (by positivity) (le_min (inv_le_one_of_one_le₀ hA) ?_) _
  exact inv_le_of_inv_le₀ (hu j) (h j)

end GeneralLinearForms.Proofs₂.LeftMajorant
