import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate

set_option maxHeartbeats 800000 in
lemma final_numerical_estimate (S bε p3 qh sb qb ρ cE d τ e' Z s w : ℝ) (hw : 2 ≤ w)
    (hS1 : 1 ≤ S) (hS : S ≤ w) (hb : 0 ≤ bε) (hb' : bε ≤ w ^ 10) (hp0 : 0 ≤ p3) (hp : p3 ≤ w ^ 30)
    (hq : 0 ≤ qh) (hsb0 : 0 ≤ sb) (hsq : (sb + p3 * qh) * w ^ 60 ≤ 2) (hqb : 0 ≤ qb) (hρ : 0 ≤ ρ) (hcE : 0 ≤ cE)
    (hd0 : 0 ≤ d) (hτ0 : 0 ≤ τ) (he0 : 0 ≤ e')
    (h1 : ρ * cE * w ^ 200 ≤ 1) (h2 : qb * (ρ * cE) * w ^ 200 ≤ 1) (h3 : d * w ^ 200 ≤ 1) (h4 : qb * d * w ^ 200 ≤ 1)
    (h5 : τ * w ^ 200 ≤ 1) (h6 : qb * τ * w ^ 200 ≤ 1) (h7 : e' * w ^ 200 ≤ 1)
    (hZ0 : 0 ≤ Z) (hs0 : 0 ≤ s) (hZ : 1 ≤ S * (Z + τ))
    (hmain : s * Z ≤ S * ((sb + p3 * qh) * (S * (bε * S * (bε * (Z + τ) + τ) + τ) + e' + τ) +
        p3 * qb * (ρ * (S * (cE * (S * (bε * S * (bε * (Z + τ) + τ) + τ) + e' + τ))) + d + τ) + τ) + p3 * e' +
      s * S * (ρ * (S * (cE * (S * (bε * S * (bε * (Z + τ) + τ) + τ) + e' + τ))) + d + τ)) :
    s * w ^ 10 ≤ 180 := by
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  set A := S * (bε * S * (bε * (Z + τ) + τ) + τ) + e' + τ with hAdef
  have hτ : τ ≤ 1 / w ^ 200 := by rw [le_div_iff₀ (by positivity)]; exact h5
  have he : e' ≤ 1 / w ^ 200 := by rw [le_div_iff₀ (by positivity)]; exact h7
  have hSb : S * bε ≤ w ^ 11 := by
    calc S * bε ≤ w * w ^ 10 := mul_le_mul hS hb' hb (by linarith)
      _ = w ^ 11 := by ring
  have hSb2 : S * bε * (S * bε) ≤ w ^ 22 := by
    calc S * bε * (S * bε) ≤ w ^ 11 * w ^ 11 := mul_le_mul hSb hSb (by positivity) (by positivity)
      _ = w ^ 22 := by ring
  have hA : A ≤ w ^ 22 * Z + 5 * w ^ 22 * (1 / w ^ 200) := by
    have e1 : A = S * bε * (S * bε) * (Z + τ) + S * bε * S * τ + S * τ + e' + τ := by rw [hAdef]; ring
    rw [e1]
    have k1 : S * bε * (S * bε) * (Z + τ) ≤ w ^ 22 * (Z + τ) := mul_le_mul_of_nonneg_right hSb2 (by positivity)
    have k2 : S * bε * S ≤ w ^ 22 := by
      calc S * bε * S ≤ w ^ 11 * w := mul_le_mul hSb hS (by linarith) (by positivity)
        _ = w ^ 12 := by ring
        _ ≤ w ^ 22 := pow_le_pow_right₀ hw1 (by norm_num)
    have k3 : S ≤ w ^ 22 := hS.trans (by simpa using pow_le_pow_right₀ hw1 (by norm_num : 1 ≤ 22))
    have k4 : (1 : ℝ) ≤ w ^ 22 := one_le_pow₀ hw1
    have t1 : S * bε * S * τ ≤ w ^ 22 * τ := mul_le_mul_of_nonneg_right k2 hτ0
    have t2 : S * τ ≤ w ^ 22 * τ := mul_le_mul_of_nonneg_right k3 hτ0
    have t3 : e' ≤ w ^ 22 * (1 / w ^ 200) := he.trans (le_mul_of_one_le_left (by positivity) k4)
    have t4 : τ ≤ w ^ 22 * (1 / w ^ 200) := hτ.trans (le_mul_of_one_le_left (by positivity) k4)
    have t5 : w ^ 22 * τ ≤ w ^ 22 * (1 / w ^ 200) := mul_le_mul_of_nonneg_left hτ (by positivity)
    nlinarith
  set v : ℝ := 1 / w ^ 200 with hv
  have hv0 : 0 < v := by positivity
  have pw : ∀ k : ℕ, k ≤ 200 → w ^ k * v = 1 / w ^ (200 - k) := by
    intro k hk
    rw [hv, mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1; omega
  have small : ∀ k : ℕ, 1 ≤ k → 1 / w ^ k ≤ 1 / 2 ^ k := by
    intro k _
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hw k)
  have hr : (sb + p3 * qh) ≤ 2 * (1 / w ^ 60) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; exact hsq
  have hρc : ρ * cE ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; exact h1
  have hqρc : qb * (ρ * cE) ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; exact h2
  have hdd : d ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; exact h3
  have hqd : qb * d ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; exact h4
  have hqτ : qb * τ ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; exact h6
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one (by positivity)]; exact one_le_pow₀ hw1
  set Δ := ρ * (S * (cE * A)) + d + τ with hΔ
  have hSA : S * A ≤ w ^ 23 * Z + 5 * w ^ 23 * v := by
    calc S * A ≤ w * (w ^ 22 * Z + 5 * w ^ 22 * v) := mul_le_mul hS hA hA0 (by positivity)
      _ = _ := by ring
  have hΔb : S * Δ ≤ w ^ 24 * v * (Z + 7) := by
    have e1 : S * Δ = S * ((ρ * cE) * (S * A)) + S * d + S * τ := by rw [hΔ]; ring
    rw [e1]
    have k1 : (ρ * cE) * (S * A) ≤ v * (w ^ 23 * Z + 5 * w ^ 23 * v) :=
      mul_le_mul hρc hSA (by positivity) hv0.le
    have k2 : S * ((ρ * cE) * (S * A)) ≤ w * (v * (w ^ 23 * Z + 5 * w ^ 23 * v)) :=
      mul_le_mul hS k1 (by positivity) (by positivity)
    have k3 : S * d ≤ w * v := mul_le_mul hS hdd hd0 (by positivity)
    have k4 : S * τ ≤ w * v := mul_le_mul hS (hτ.trans (le_of_eq hv.symm)) hτ0 (by positivity)
    have k5 : w * v ≤ w ^ 24 * v := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hw1 (by norm_num : 1 ≤ 24)) hv0.le
    have k6 : w * (v * (5 * w ^ 23 * v)) ≤ 5 * w ^ 24 * v := by
      have : w * (v * (5 * w ^ 23 * v)) = 5 * w ^ 24 * v * v := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hv1
    have k7 : w * (v * (w ^ 23 * Z + 5 * w ^ 23 * v)) = w ^ 24 * v * Z + w * (v * (5 * w ^ 23 * v)) := by ring
    have k8 : w ^ 24 * v * (Z + 7) = w ^ 24 * v * Z + 7 * (w ^ 24 * v) := by ring
    linarith
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  set Γ := (sb + p3 * qh) * A + p3 * qb * Δ with hΓ
  have hqΔ : qb * Δ ≤ w ^ 23 * v * (Z + 7) := by
    have e1 : qb * Δ = (qb * (ρ * cE)) * (S * A) + qb * d + qb * τ := by rw [hΔ]; ring
    rw [e1]
    have k1 : (qb * (ρ * cE)) * (S * A) ≤ v * (w ^ 23 * Z + 5 * w ^ 23 * v) :=
      mul_le_mul hqρc hSA (by positivity) hv0.le
    have k6 : v * (5 * w ^ 23 * v) ≤ 5 * w ^ 23 * v := by
      have : v * (5 * w ^ 23 * v) = 5 * w ^ 23 * v * v := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hv1
    have k7 : v ≤ w ^ 23 * v := le_mul_of_one_le_left hv0.le (one_le_pow₀ hw1)
    have k8 : v * (w ^ 23 * Z + 5 * w ^ 23 * v) = w ^ 23 * v * Z + v * (5 * w ^ 23 * v) := by ring
    have k9 : w ^ 23 * v * (Z + 7) = w ^ 23 * v * Z + 7 * (w ^ 23 * v) := by ring
    linarith
  have hR1 : S * (Γ + τ) + p3 * e' ≤ 2 * (1 / w ^ 37) * (Z + 5 * v) + w ^ 54 * v * (Z + 7) + 2 * (w ^ 30 * v) := by
    have e1 : S * (Γ + τ) + p3 * e' = (sb + p3 * qh) * (S * A) + S * p3 * (qb * Δ) + S * τ + p3 * e' := by
      rw [hΓ]; ring
    rw [e1]
    have k1 : (sb + p3 * qh) * (S * A) ≤ 2 * (1 / w ^ 60) * (w ^ 23 * Z + 5 * w ^ 23 * v) :=
      mul_le_mul hr hSA (by positivity) (by positivity)
    have k1' : 2 * (1 / w ^ 60) * (w ^ 23 * Z + 5 * w ^ 23 * v) = 2 * (1 / w ^ 37) * (Z + 5 * v) := by
      field_simp
    have hSp : S * p3 ≤ w ^ 31 := by
      calc S * p3 ≤ w * w ^ 30 := mul_le_mul hS hp hp0 (by positivity)
        _ = w ^ 31 := by ring
    have k2 : S * p3 * (qb * Δ) ≤ w ^ 31 * (w ^ 23 * v * (Z + 7)) :=
      mul_le_mul hSp hqΔ (mul_nonneg hqb hΔ0) (by positivity)
    have k2' : w ^ 31 * (w ^ 23 * v * (Z + 7)) = w ^ 54 * v * (Z + 7) := by ring
    have k3 : S * τ ≤ w ^ 30 * v := by
      calc S * τ ≤ w * v := mul_le_mul hS (hτ.trans (le_of_eq hv.symm)) hτ0 (by positivity)
        _ ≤ w ^ 30 * v := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hw1 (by norm_num : 1 ≤ 30)) hv0.le
    have k4 : p3 * e' ≤ w ^ 30 * v := mul_le_mul hp (he.trans (le_of_eq hv.symm)) he0 (by positivity)
    linarith
  have hwv : ∀ k : ℕ, 1 ≤ k → w * 2 ^ (k - 1) ≤ w ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    rw [mul_comm (w ^ m)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hw m) (by positivity)
  have tiny : ∀ (k : ℕ) (C : ℝ), 1 ≤ k → 0 ≤ C → 2 * C ≤ 2 ^ (k - 1) → C * (1 / w ^ k) ≤ 1 / (2 * w) := by
    intro k C hk hC h2
    have := hwv k hk
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc C * (2 * w) = (2 * C) * w := by ring
      _ ≤ 2 ^ (k - 1) * w := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = w * 2 ^ (k - 1) := by ring
      _ ≤ w ^ k := this
  have hwv1 : w * v ≤ 1 / 2 := by
    have e1 := pw 1 (by norm_num)
    rw [pow_one] at e1
    rw [e1]
    have := tiny 199 1 (by norm_num) (by norm_num) (by norm_num)
    have h2 : 1 / (2 * w) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    simpa using this.trans h2
  have hZl : 1 / (2 * w) ≤ Z := by
    have k1 : S * (Z + τ) ≤ w * (Z + v) := mul_le_mul hS (by linarith [hτ.trans (le_of_eq hv.symm)]) (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have e2 : w * (Z + v) = w * Z + w * v := by ring
    linarith only [hZ, k1, hwv1, e2]
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZl
  have hc : w ^ 24 * v * (Z + 7) ≤ Z / 2 := by
    rw [pw 24 (by norm_num)]
    have a1 : 1 / w ^ 176 ≤ 1 / 4 := (small 176 (by norm_num)).trans (by norm_num)
    have a2 := (tiny 176 28 (by norm_num) (by norm_num) (by norm_num)).trans hZl
    have a3 : 1 / w ^ (200 - 24) * Z ≤ 1 / 4 * Z := mul_le_mul_of_nonneg_right a1 hZ0
    have e3 : 1 / w ^ (200 - 24) * (Z + 7) = 1 / w ^ (200 - 24) * Z + 7 * (1 / w ^ 176) := by norm_num; ring
    rw [e3]
    linarith only [a2, a3]
  have hmain' : s * Z ≤ S * (Γ + τ) + p3 * e' + s * (w ^ 24 * v * (Z + 7)) :=
    hmain.trans (by have := mul_le_mul_of_nonneg_left hΔb hs0; rw [← mul_assoc] at this; linarith)
  have hsZ : s * Z ≤ 2 * (S * (Γ + τ) + p3 * e') := by
    have := mul_le_mul_of_nonneg_left hc hs0
    have e4 : s * (Z / 2) = s * Z / 2 := by ring
    linarith only [hmain', this, e4]
  have b1 : w ^ 10 * (2 * (1 / w ^ 37) * Z) ≤ 2 * Z := by
    have : w ^ 10 * (1 / w ^ 37) = 1 / w ^ 27 := by field_simp
    have h27 : 1 / w ^ 27 ≤ 1 := (small 27 (by norm_num)).trans (by norm_num)
    have e5 : w ^ 10 * (2 * (1 / w ^ 37) * Z) = 2 * ((1 / w ^ 27) * Z) := by rw [← this]; ring
    rw [e5]
    have := mul_le_mul_of_nonneg_right h27 hZ0
    linarith only [this]
  have b2 : w ^ 10 * (2 * (1 / w ^ 37) * (5 * v)) ≤ Z := by
    have : w ^ 10 * (2 * (1 / w ^ 37) * (5 * v)) = 10 * (1 / w ^ 227) := by rw [hv]; field_simp; ring
    rw [this]; exact (tiny 227 10 (by norm_num) (by norm_num) (by norm_num)).trans hZl
  have b3 : w ^ 10 * (w ^ 54 * v * Z) ≤ Z := by
    have : w ^ 10 * (w ^ 54 * v * Z) = (w ^ 64 * v) * Z := by ring
    rw [this, pw 64 (by norm_num)]
    have : 1 / w ^ (200 - 64) ≤ 1 := (small 136 (by norm_num)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_right this hZ0
    linarith only [this]
  have b4 : w ^ 10 * (w ^ 54 * v * 7) ≤ Z := by
    have : w ^ 10 * (w ^ 54 * v * 7) = 7 * (w ^ 64 * v) := by ring
    rw [this, pw 64 (by norm_num)]
    exact (tiny 136 7 (by norm_num) (by norm_num) (by norm_num)).trans hZl
  have b5 : w ^ 10 * (2 * (w ^ 30 * v)) ≤ Z := by
    have : w ^ 10 * (2 * (w ^ 30 * v)) = 2 * (w ^ 40 * v) := by ring
    rw [this, pw 40 (by norm_num)]
    exact (tiny 160 2 (by norm_num) (by norm_num) (by norm_num)).trans hZl
  have hw10 : 0 < w ^ 10 := by positivity
  have hfin : w ^ 10 * (s * Z) ≤ 2 * (6 * Z) := by
    have := mul_le_mul_of_nonneg_left (hsZ.trans (by linarith only [hR1] : 2 * (S * (Γ + τ) + p3 * e') ≤
      2 * (2 * (1 / w ^ 37) * (Z + 5 * v) + w ^ 54 * v * (Z + 7) + 2 * (w ^ 30 * v)))) hw10.le
    have e : w ^ 10 * (2 * (2 * (1 / w ^ 37) * (Z + 5 * v) + w ^ 54 * v * (Z + 7) + 2 * (w ^ 30 * v))) =
        2 * (w ^ 10 * (2 * (1 / w ^ 37) * Z) + w ^ 10 * (2 * (1 / w ^ 37) * (5 * v)) + w ^ 10 * (w ^ 54 * v * Z) +
          w ^ 10 * (w ^ 54 * v * 7) + w ^ 10 * (2 * (w ^ 30 * v))) := by ring
    rw [e] at this
    linarith only [this, b1, b2, b3, b4, b5]
  have h12 : s * w ^ 10 * Z ≤ 12 * Z := by
    have e6 : s * w ^ 10 * Z = w ^ 10 * (s * Z) := by ring
    linarith only [hfin, e6]
  have := le_of_mul_le_mul_right h12 hZpos
  linarith only [this]

end ArtinGaloisProofs.CutoffOperatorEstimate
