import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements

namespace PadicSections.G

private lemma succ_mul_lt_of_mul_self_le_of_sq_lt (x y K : ℕ) (hxy : x * x ≤ y) (hK : (K + 1) ^ 2 < y) :
    (K + 1) * x < y := by
  rcases le_or_gt x (K + 1) with h | h
  · calc (K + 1) * x ≤ (K + 1) * (K + 1) := Nat.mul_le_mul_left _ h
      _ = (K + 1) ^ 2 := by ring
      _ < y := hK
  · calc (K + 1) * x < x * x := Nat.mul_lt_mul_of_pos_right h (by omega)
      _ ≤ y := hxy

private lemma mul_pow_eq_of_div_gcd_dvd_sub (p C a e : ℕ) (u v : ℤ) (hp : 2 ≤ p) (hC : 0 < C)
    (ha : (C * (u.natAbs + v.natAbs) + 1) ^ 2 < p ^ a) (he : 2 * e ≤ a)
    (hd : (((p ^ a - 1) / Nat.gcd C (p ^ a - 1) : ℕ) : ℤ) ∣ u * (p : ℤ) ^ e - v) :
    u * (p : ℤ) ^ e = v := by
  set g := Nat.gcd C (p ^ a - 1) with hg
  set N := (p ^ a - 1) / g with hN
  have hgC : g ≤ C := Nat.le_of_dvd hC (Nat.gcd_dvd_left _ _)
  have hNg : N * g = p ^ a - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hpe : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
  have hxx : p ^ e * p ^ e ≤ p ^ a := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlt := succ_mul_lt_of_mul_self_le_of_sq_lt (p ^ e) (p ^ a) (C * (u.natAbs + v.natAbs)) hxx ha
  have habs : (u * (p : ℤ) ^ e - v).natAbs ≤ (u.natAbs + v.natAbs) * p ^ e := by
    have h1 := Int.natAbs_sub_le (u * (p : ℤ) ^ e) v
    have h2 : (u * (p : ℤ) ^ e).natAbs = u.natAbs * p ^ e := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have h3 : v.natAbs ≤ v.natAbs * p ^ e := Nat.le_mul_of_pos_right _ hpe
    rw [h2] at h1
    calc _ ≤ u.natAbs * p ^ e + v.natAbs := h1
      _ ≤ u.natAbs * p ^ e + v.natAbs * p ^ e := by omega
      _ = _ := by ring
  have hCd : C * (u * (p : ℤ) ^ e - v).natAbs < N * C := by
    have h4 : C * (u * (p : ℤ) ^ e - v).natAbs ≤ C * (u.natAbs + v.natAbs) * p ^ e := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ habs
    have h5 : N * g ≤ N * C := Nat.mul_le_mul_left _ hgC
    have h6 : (C * (u.natAbs + v.natAbs) + 1) * p ^ e
        = C * (u.natAbs + v.natAbs) * p ^ e + p ^ e := by ring
    omega
  have hlt2 : (u * (p : ℤ) ^ e - v).natAbs < N := by
    rw [mul_comm N C] at hCd
    exact Nat.lt_of_mul_lt_mul_left hCd
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hlt2)
  linarith

private lemma exists_modEq_mul_zpow_eq_of_dvd (p C a j : ℕ) (n₁ n₂ : ℤ) (hp : 2 ≤ p) (hC : 0 < C) (hja : j < a)
    (ha : (C * (n₁.natAbs + n₂.natAbs) + 1) ^ 2 < p ^ a)
    (hd : (((p ^ a - 1) / Nat.gcd C (p ^ a - 1) : ℕ) : ℤ) ∣ n₁ * (p : ℤ) ^ j - n₂) :
    ∃ i : ℤ, (j : ℤ) ≡ i [ZMOD (a : ℤ)] ∧ (n₁ : ℚ) * (p : ℚ) ^ i = n₂ := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rcases le_or_gt (2 * j) a with h | h
  · refine ⟨j, Int.ModEq.refl _, ?_⟩
    have := mul_pow_eq_of_div_gcd_dvd_sub p C a j n₁ n₂ hp hC ha h hd
    rw [zpow_natCast]; exact_mod_cast this
  · set k := a - j with hk
    have hka : 2 * k ≤ a := by omega
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    have hdN : (((p ^ a - 1) / Nat.gcd C (p ^ a - 1) : ℕ) : ℤ) ∣ (p : ℤ) ^ a - 1 := by
      have h1 : ((p ^ a - 1) / Nat.gcd C (p ^ a - 1)) ∣ p ^ a - 1 :=
        Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
      have h2 := Int.natCast_dvd_natCast.mpr h1
      rwa [Nat.cast_sub hpa, Nat.cast_pow, Nat.cast_one] at h2
    have hjk : (p : ℤ) ^ k * (p : ℤ) ^ j = (p : ℤ) ^ a := by
      rw [← pow_add]; congr 1; omega
    have hd2 : (((p ^ a - 1) / Nat.gcd C (p ^ a - 1) : ℕ) : ℤ) ∣ n₂ * (p : ℤ) ^ k - n₁ := by
      have e : n₂ * (p : ℤ) ^ k - n₁
          = n₁ * ((p : ℤ) ^ a - 1) - (p : ℤ) ^ k * (n₁ * (p : ℤ) ^ j - n₂) := by
        rw [← hjk]; ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hdN _) (dvd_mul_of_dvd_right hd _)
    have ha2 : (C * (n₂.natAbs + n₁.natAbs) + 1) ^ 2 < p ^ a := by rwa [add_comm n₂.natAbs]
    have hz := mul_pow_eq_of_div_gcd_dvd_sub p C a k n₂ n₁ hp hC ha2 hka hd2
    refine ⟨-(k : ℤ), ?_, ?_⟩
    · apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
      exact ⟨1, by push_cast [hk, Nat.cast_sub hja.le]; ring⟩
    · have hq : (n₂ : ℚ) * (p : ℚ) ^ k = n₁ := by exact_mod_cast hz
      rw [← hq, zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), mul_one]

private lemma dvd_and_mod_eq_of_chain (a j : ℕ → ℕ) (hdiv : ∀ b, a b ∣ a (b + 1))
    (hjl : ∀ b, j b < a b) (hjc : ∀ b, j (b + 1) % a b = j b) (b : ℕ) :
    ∀ B, b ≤ B → a b ∣ a B ∧ j B % a b = j b := by
  intro B hB
  induction B, hB using Nat.le_induction with
  | base => exact ⟨dvd_rfl, Nat.mod_eq_of_lt (hjl b)⟩
  | succ B hbB ih =>
    refine ⟨ih.1.trans (hdiv B), ?_⟩
    rw [← Nat.mod_mod_of_dvd _ ih.1, hjc B, ih.2]

theorem freeRat_holds : FreeRat := by
  intro p C n₁ n₂ a j hp hC hn₁ hn₂ hpos hdiv hunb hjl hjc hd
  have hp2 := hp.two_le
  set K := C * (n₁.natAbs + n₂.natAbs) with hK
  obtain ⟨B₀, hB₀⟩ := hunb ((K + 1) ^ 2)
  have hch := dvd_and_mod_eq_of_chain a j hdiv hjl hjc
  have norms_le_uniformBound : ∀ B, B₀ ≤ B → (K + 1) ^ 2 < p ^ a B := fun B hB =>
    lt_of_lt_of_le hB₀ (le_trans (Nat.le_of_dvd (hpos B) (hch B₀ B hB).1)
      (Nat.lt_pow_self (by omega)).le)
  have hex : ∀ B, B₀ ≤ B → ∃ i : ℤ, (j B : ℤ) ≡ i [ZMOD (a B : ℤ)] ∧ (n₁ : ℚ) * (p : ℚ) ^ i = n₂ :=
    fun B hB => exists_modEq_mul_zpow_eq_of_dvd p C (a B) (j B) n₁ n₂ hp2 hC (hjl B) (norms_le_uniformBound B hB) (hd B)
  obtain ⟨i, -, hi⟩ := hex B₀ le_rfl
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp1 : (p : ℚ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
  have hn0 : (n₁ : ℚ) ≠ 0 := by exact_mod_cast hn₁
  have huniq : ∀ i' : ℤ, (n₁ : ℚ) * (p : ℚ) ^ i' = n₂ → i' = i := by
    intro i' h'
    apply zpow_right_injective₀ hp0 hp1
    exact mul_left_cancel₀ hn0 (h'.trans hi.symm)
  refine ⟨i, fun b => ?_, hi⟩
  obtain ⟨i', hm, h'⟩ := hex (max b B₀) (le_max_right _ _)
  rw [huniq i' h'] at hm
  obtain ⟨hdv, hmod⟩ := hch b (max b B₀) (le_max_left _ _)
  have hm2 : (j (max b B₀) : ℤ) ≡ i [ZMOD (a b : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdv) hm
  refine Int.ModEq.trans ?_ hm2
  rw [Int.modEq_iff_dvd]
  refine ⟨(j (max b B₀) / a b : ℕ), ?_⟩
  have := Nat.div_add_mod (j (max b B₀)) (a b)
  rw [hmod] at this
  have : (j (max b B₀) : ℤ) = (a b : ℤ) * ((j (max b B₀) / a b : ℕ) : ℤ) + j b := by
    exact_mod_cast this.symm
  linarith

end PadicSections.G
