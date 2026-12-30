import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.RankOneElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.EntryBounds

open Matrix RamanujanSelberg GeneralLinearForms.SymmetricFunctions

namespace GeneralLinearForms.Proofs₂.TypeCuspidality

variable {K : Type} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
theorem choose_t {Q ρ : ℝ} (m : ℕ) (hρ0 : 0 < ρ) (hρm : ρ ^ m = Q) (δ ϖ : Kˣ)
    (hϖ : ‖ϖ.val‖ = Q⁻¹) (z : K) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) (a b : ℕ)
    (hab : a + 1 = b ∨ (a + 1 = m ∧ b = 0)) :
    ∃ t : K, t ≠ 0 ∧ ‖t‖ * (‖δ.val‖ * ρ) ^ a * ρ ≤ (‖δ.val‖ * ρ) ^ b ∧
      (if a + 1 = b then t else 0) + (if a + 1 = m ∧ b = 0 then t * δ.val ^ m / ϖ.val else 0) = δ.val * z := by
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  have hδ := δ.ne_zero
  have hϖ0 := ϖ.ne_zero
  have hQ : 0 < Q := by rw [← hρm]; positivity
  rcases hab with h1 | ⟨h1, h2⟩
  · refine ⟨δ.val * z, mul_ne_zero hδ hz0, ?_, ?_⟩
    · rw [← h1, pow_succ, norm_mul]
      calc ‖δ.val‖ * ‖z‖ * (‖δ.val‖ * ρ) ^ a * ρ = ‖z‖ * ((‖δ.val‖ * ρ) ^ a * (‖δ.val‖ * ρ)) := by ring
        _ ≤ 1 * ((‖δ.val‖ * ρ) ^ a * (‖δ.val‖ * ρ)) := mul_le_mul_of_nonneg_right hz (by positivity)
        _ = _ := one_mul _
    · rw [if_pos h1, if_neg (fun hh => by omega), add_zero]
  · refine ⟨z * ϖ.val * δ.val / δ.val ^ m,
      div_ne_zero (mul_ne_zero (mul_ne_zero hz0 hϖ0) hδ) (pow_ne_zero _ hδ), ?_, ?_⟩
    · rw [h2, pow_zero, norm_div, norm_mul, norm_mul, norm_pow, hϖ]
      have e : ‖δ.val‖ ^ m * Q = (‖δ.val‖ * ρ) ^ a * ρ * ‖δ.val‖ := by
        rw [← hρm, ← mul_pow, ← h1, pow_succ]; ring
      have hp : 0 < ‖δ.val‖ ^ m * Q := by positivity
      calc ‖z‖ * Q⁻¹ * ‖δ.val‖ / ‖δ.val‖ ^ m * (‖δ.val‖ * ρ) ^ a * ρ
          = ‖z‖ * (((‖δ.val‖ * ρ) ^ a * ρ * ‖δ.val‖) / (‖δ.val‖ ^ m * Q)) := by field_simp
        _ = ‖z‖ := by rw [← e, div_self hp.ne', mul_one]
        _ ≤ 1 := hz
    · rw [if_neg (by omega), if_pos ⟨h1, h2⟩, zero_add]; field_simp

omit [IsUltrametricDist K] in
theorem bounds {m : ℕ} {ρ d : ℝ} (hρ0 : 0 < ρ) (hd : 0 < d) (t : K) (ht : t ≠ 0) (x y : Fin m → K) (a b : Fin m)
    (hxa : x a = 1) (hxb : ∀ c ≠ a, ‖x c‖ * (d * ρ) ^ c.val < (d * ρ) ^ a.val) (hyb : y b = 1)
    (hya : ∀ e ≠ b, ‖y e‖ * (d * ρ) ^ b.val < (d * ρ) ^ e.val)
    (hT : ‖t‖ * (d * ρ) ^ a.val * ρ ≤ (d * ρ) ^ b.val) (c e : Fin m) :
    ‖t * x c * y e‖ ≤ d ^ ((e.val : ℤ) - c.val) * ρ ^ ((e.val : ℤ) - c.val - 1) ∧
      (¬ (c = a ∧ e = b) → ‖t * x c * y e‖ < d ^ ((e.val : ℤ) - c.val) * ρ ^ ((e.val : ℤ) - c.val - 1)) := by
  rw [conv hd hρ0]
  have hD : ∀ n : ℕ, 0 < (d * ρ) ^ n := fun n => by positivity
  have hden : 0 < (d * ρ) ^ c.val * ρ := mul_pos (hD _) hρ0
  rw [le_div_iff₀ hden, lt_div_iff₀ hden, norm_mul, norm_mul]
  by_cases hce : c = a ∧ e = b
  · obtain ⟨rfl, rfl⟩ := hce
    refine ⟨?_, fun h => absurd ⟨rfl, rfl⟩ h⟩
    rw [hxa, hyb, norm_one, mul_one, mul_one, ← mul_assoc]; exact hT
  · have hxle : ‖x c‖ * (d * ρ) ^ c.val ≤ (d * ρ) ^ a.val := by
      by_cases hc : c = a
      · rw [hc, hxa, norm_one, one_mul]
      · exact (hxb c hc).le
    have hyle : ‖y e‖ * (d * ρ) ^ b.val ≤ (d * ρ) ^ e.val := by
      by_cases he : e = b
      · rw [he, hyb, norm_one, one_mul]
      · exact (hya e he).le
    have h1 : (‖x c‖ * (d * ρ) ^ c.val) * (‖y e‖ * (d * ρ) ^ b.val) < (d * ρ) ^ a.val * (d * ρ) ^ e.val := by
      by_cases hc : c = a
      · have he : e ≠ b := fun h => hce ⟨hc, h⟩
        calc (‖x c‖ * (d * ρ) ^ c.val) * (‖y e‖ * (d * ρ) ^ b.val)
            ≤ (d * ρ) ^ a.val * (‖y e‖ * (d * ρ) ^ b.val) :=
              mul_le_mul_of_nonneg_right hxle (mul_nonneg (norm_nonneg _) (hD _).le)
          _ < _ := mul_lt_mul_of_pos_left (hya e he) (hD _)
      · calc (‖x c‖ * (d * ρ) ^ c.val) * (‖y e‖ * (d * ρ) ^ b.val)
            ≤ (‖x c‖ * (d * ρ) ^ c.val) * (d * ρ) ^ e.val :=
              mul_le_mul_of_nonneg_left hyle (mul_nonneg (norm_nonneg _) (hD _).le)
          _ < _ := mul_lt_mul_of_pos_right (hxb c hc) (hD _)
    have hs : ‖t‖ * ‖x c‖ * ‖y e‖ * ((d * ρ) ^ c.val * ρ) < (d * ρ) ^ e.val := by
      have := star (norm_pos_iff.2 ht) hρ0 (hD b.val) (hD e.val) hT h1
      calc ‖t‖ * ‖x c‖ * ‖y e‖ * ((d * ρ) ^ c.val * ρ)
          = ‖t‖ * ‖x c‖ * ‖y e‖ * (d * ρ) ^ c.val * ρ := by ring
        _ < _ := this
    exact ⟨hs.le, fun _ => hs⟩

theorem pure (hech : GeneralLinearForms.ConverseTheoremPreliminaries.UltrametricEchelonForm) {m : ℕ} {Q : ℝ} (hQ : 1 < Q) (hval : ∀ x : K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = Q ^ j)
    (δ ϖ : Kˣ) (hϖ : ‖ϖ.val‖ = Q⁻¹) (Ψ : K → ℂ) (hadd : ∀ x y, Ψ (x + y) = Ψ x * Ψ y)
    (htr : ∀ x, ‖x‖ < ‖δ.val‖ → Ψ x = 1) (z : K) (hz : ‖z‖ ≤ 1) (hΨ : Ψ (δ.val * z) ≠ 1)
    (h : GL (Fin m) K) (i : ℕ) (hi0 : 0 < i) (him : i < m) :
    ∃ X : Blk m i → K, (∀ a b : Fin m, if a < b then ‖(h⁻¹ * uni X * h).val a b‖ ≤ ‖δ.val‖ ^ ((b.val : ℤ) - a.val)
        else if a = b then ‖(h⁻¹ * uni X * h).val a b - 1‖ < 1
        else ‖(h⁻¹ * uni X * h).val a b‖ < ‖δ.val‖ ^ ((b.val : ℤ) - a.val)) ∧
      Ψ ((sup 0 (h⁻¹ * uni X * h) + ∑ a : Fin m, ∑ b : Fin m,
        if a.val + 1 = m ∧ b.val = 0 then (h⁻¹ * uni X * h).val a b * δ.val ^ m / ϖ.val else 0) / 1) ≠ 1 := by
  have hm : 2 ≤ m := by omega
  have hd : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  obtain ⟨ρ, hρ, hρm⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ m = Q :=
    ⟨Q ^ ((m : ℝ)⁻¹), Real.one_lt_rpow hQ (by positivity), Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨nn, hn⟩ := hval δ.val δ.ne_zero
  have hD : ∀ n : ℕ, 0 < (‖δ.val‖ * ρ) ^ n := fun n => by positivity
  have hz0 : z ≠ 0 := by
    intro e; rw [e, mul_zero] at hΨ
    exact hΨ (htr 0 (by rw [norm_zero]; exact hd))
  obtain ⟨I, hcard, hI1, hI2⟩ := hech K m (fun a => (‖δ.val‖ * ρ) ^ a.val) (InverseFlagSubspace h i) (fun a => hD _) (by
    intro a b s t hs hst
    have ht : t ≠ 0 := by
      intro e
      rw [e, norm_zero, zero_mul] at hst
      exact (mul_pos (norm_pos_iff.2 hs) (hD a.val)).ne' hst
    obtain ⟨j, hj⟩ := hval s hs
    obtain ⟨j', hj'⟩ := hval t ht
    exact Fin.ext (sep hρ hρm hn hj hj' a.2 b.2 hst))
  obtain ⟨a, haI, b, hbI, hab⟩ := succ_ex I (by rw [hcard]; exact (finrank_inverseFlagSubspace_pos_lt h i hi0 him).1)
    (by rw [hcard]; exact (finrank_inverseFlagSubspace_pos_lt h i hi0 him).2)
  obtain ⟨x, hxV, hxa, hxb⟩ := hI1 a haI
  obtain ⟨y, hyV, hyb, hya⟩ := hI2 b hbI
  obtain ⟨t, ht0, hT, hsp⟩ := choose_t m hρ0 hρm δ ϖ hϖ z hz0 hz a.val b.val hab
  obtain ⟨X, hX⟩ := rank_one h i t x y hxV hyV
  have hb := bounds hρ0 hd t ht0 x y a b hxa hxb hyb hya hT
  refine ⟨X, inj_form hρ hρm hQ hval δ _ (fun c e => t * x c * y e) hX (fun c e => (hb c e).1),
    chi_form hm hρ hρm δ ϖ hϖ Ψ hadd htr z hΨ _ (fun c e => t * x c * y e) hX a b (fun c e => (hb c e).2) ?_⟩
  simp only [hxa, hyb, mul_one]
  exact hsp

end GeneralLinearForms.Proofs₂.TypeCuspidality
