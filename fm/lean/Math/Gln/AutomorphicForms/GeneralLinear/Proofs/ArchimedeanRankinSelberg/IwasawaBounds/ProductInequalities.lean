import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Majorants

open Finset

namespace GeneralLinearForms.Proofs₂.IwasawaWhittakerDecay

theorem fin (w ρ P A H Hτ Yn b Bq : ℝ) (K r r₀ N : ℕ) (hw : 0 ≤ w) (hρ : 1 ≤ ρ) (hP : 0 ≤ P) (hA : 1 ≤ A) (hH : 1 ≤ H) (hHτ : 0 ≤ Hτ) (hY : 0 ≤ Yn) (hb : 0 ≤ b) (hBq : 0 ≤ Bq)
    (h0 : w * ρ ^ (K * (2 * r + 1) * N) ≤ b * Bq * Hτ ^ r₀) (h1 : P * A ≤ (((K : ℝ) + 1) * ρ ^ K) ^ (2 * r + 1))
    (h2 : Hτ ≤ K * (H * (1 + Yn)) ^ K) (h3 : 1 + Yn ≤ 2 ^ r * H * A) :
    w * (P * A) ^ N ≤ ((K : ℝ) + 1) ^ ((2 * r + 1) * N) * b * (K : ℝ) ^ r₀ * 2 ^ (r * (K * r₀)) * Bq * (H * A) ^ (2 * K * r₀) := by
  have a1 : (P * A) ^ N ≤ ((K : ℝ) + 1) ^ ((2 * r + 1) * N) * ρ ^ (K * (2 * r + 1) * N) := by
    calc (P * A) ^ N ≤ ((((K : ℝ) + 1) * ρ ^ K) ^ (2 * r + 1)) ^ N := pow_le_pow_left₀ (by positivity) h1 N
      _ = _ := by rw [← pow_mul, mul_pow, ← pow_mul, mul_assoc K]
  have a2 : H * (1 + Yn) ≤ 2 ^ r * (H * A) ^ 2 := by
    calc H * (1 + Yn) ≤ H * (2 ^ r * H * A) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 ^ r * (H * H * A * 1) := by ring
      _ ≤ 2 ^ r * (H * H * A * A) := by gcongr
      _ = _ := by ring
  have a3 : Hτ ^ r₀ ≤ (K : ℝ) ^ r₀ * 2 ^ (r * (K * r₀)) * (H * A) ^ (2 * K * r₀) := by
    calc Hτ ^ r₀ ≤ (K * (2 ^ r * (H * A) ^ 2) ^ K) ^ r₀ :=
          pow_le_pow_left₀ hHτ (h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a2 K) (by positivity))) r₀
      _ = _ := by rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_assoc 2 K, mul_assoc]
  calc w * (P * A) ^ N ≤ w * (((K : ℝ) + 1) ^ ((2 * r + 1) * N) * ρ ^ (K * (2 * r + 1) * N)) := mul_le_mul_of_nonneg_left a1 hw
    _ = ((K : ℝ) + 1) ^ ((2 * r + 1) * N) * (w * ρ ^ (K * (2 * r + 1) * N)) := by ring
    _ ≤ ((K : ℝ) + 1) ^ ((2 * r + 1) * N) * (b * Bq * ((K : ℝ) ^ r₀ * 2 ^ (r * (K * r₀)) * (H * A) ^ (2 * K * r₀))) :=
        mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left a3 (by positivity))) (by positivity)
    _ = _ := by ring

theorem pa (r : ℕ) (a b : Fin r → ℝ) (z κ : ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hz0 : 0 ≤ z) (ha : ∀ i, a i ≤ κ) (hb : ∀ i, b i ≤ κ) (hz : z ≤ κ) :
    (∏ i, (1 + a i) * (1 + b i)) * (1 + z) ≤ (1 + κ) ^ (2 * r + 1) := by
  have hκ : 0 ≤ κ := hz0.trans hz
  have h1 : ∏ i, (1 + a i) * (1 + b i) ≤ ∏ _i : Fin r, (1 + κ) ^ 2 := prod_le_prod₀ (fun i _ => by have := ha0 i; have := hb0 i; positivity) fun i _ => by
    rw [sq]; exact mul_le_mul (by linarith [ha i]) (by linarith [hb i]) (by linarith [hb0 i]) (by positivity)
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul] at h1
  rw [pow_succ]
  exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)

theorem one_le_prod_of_forall_one_le {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i, f i := by
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hf i

theorem le_prod_of_forall_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) (j : ι) : f j ≤ ∏ i, f i := by
  rw [← mul_prod_erase univ f (mem_univ j)]
  have : 1 ≤ ∏ i ∈ univ.erase j, f i := by
    calc (1 : ℝ) = ∏ _i ∈ univ.erase j, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hf i
  exact le_mul_of_one_le_right (by linarith [hf j]) this

end GeneralLinearForms.Proofs₂.IwasawaWhittakerDecay
