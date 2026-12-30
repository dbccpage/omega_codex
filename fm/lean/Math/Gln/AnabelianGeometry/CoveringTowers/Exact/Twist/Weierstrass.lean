import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Growth

open Polynomial

variable {p n : ℕ} [hp : Fact p.Prime] {ζ : PadicAlgCl p}

theorem norm_natCast (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']

theorem norm_aeval_le_one (hζ : ‖ζ‖ ≤ 1) (P : ℤ_[p][X]) : ‖aeval ζ P‖ ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' => exact map_add (aeval ζ) P P' ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
  | monomial n a =>
    rw [aeval_monomial, norm_mul, norm_pow, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], norm_algebraMap']
    exact (mul_le_of_le_one_left (by positivity) a.2).trans (pow_le_one₀ (norm_nonneg _) hζ)

theorem norm_lt_norm_sub_one (h₂ : 2 < p) (hζ : IsPrimitiveRoot ζ p) : ‖(p : PadicAlgCl p)‖ < ‖ζ - 1‖ := by
  obtain ⟨z, hz, h⟩ := hζ.self_sub_one_pow_dvd_order h₂
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ hz
  have hP := norm_aeval_le_one (hζ.isOfFinOrder hp.out.ne_zero).norm_eq_one.le (P.map (algebraMap ℤ _))
  rw [aeval_map_algebraMap] at hP
  have h₀ : 0 < ‖(p : PadicAlgCl p)‖ := by simpa using hp.out.ne_zero
  have h₁ : ‖(p : PadicAlgCl p)‖ < 1 := norm_natCast (p := p) p ▸ Padic.norm_p_lt_one
  have : ‖(p : PadicAlgCl p)‖ ≤ ‖ζ - 1‖ ^ 2 := by
    rw [h, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) hP
  by_contra! hle
  nlinarith [norm_nonneg (ζ - 1)]

theorem exists_eq_add_of_map_eq {P P' : ℤ_[p][X]} (h : P.map PadicInt.toZMod = P'.map PadicInt.toZMod) :
    ∃ A : ℤ_[p][X], P = p * A + P' := by
  obtain ⟨A, hA⟩ := (C_dvd_iff_dvd_coeff (p : ℤ_[p]) (P - P')).2 fun i => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simpa [sub_eq_zero] using congr(coeff $h i)
  exact ⟨A, by simpa [sub_eq_iff_eq_add] using hA⟩

theorem exists_eq_of_norm_aeval_le (h₂ : 2 < p) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) {P : ℤ_[p][X]}
    (hP : ‖aeval ζ P‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ A B : ℤ_[p][X], P = (p : ℤ_[p][X]) * A + (X ^ p ^ n - 1) * B := by
  have hs := map_surjective _ (ZMod.ringHom_surjective (PadicInt.toZMod (p := p)))
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (prime_X_sub_C 1) (p ^ (n + 1))).1
    (gcd_dvd_right (P.map PadicInt.toZMod) _)
  rcases le_total (p ^ n) i with h | h
  · obtain ⟨B, hB⟩ := ((pow_dvd_pow _ h).trans hi.symm.dvd).trans (gcd_dvd_left _ _)
    obtain ⟨B, rfl⟩ := hs B
    exact exists_comm.1 ⟨B, exists_eq_add_of_map_eq (by simpa [sub_pow_char_pow] using hB)⟩
  obtain ⟨A, B, hAB⟩ := (gcd_dvd_iff_exists _ _).1 (hi.dvd.trans (pow_dvd_pow _ h))
  obtain ⟨A, rfl⟩ := hs A
  obtain ⟨B, rfl⟩ := hs B
  obtain ⟨D, hD⟩ := exists_eq_add_of_map_eq (P := X ^ p ^ n - 1) (P' := P * A + (X ^ p ^ (n + 1) - 1) * B)
    (by simpa [sub_pow_char_pow] using hAB)
  have h₁ := norm_aeval_le_one (hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one.le
  refine absurd ?_ (norm_lt_norm_sub_one h₂ (hζ.pow (NeZero.pos _) (pow_succ p n))).not_ge
  rw [show ζ ^ p ^ n - 1 = p * aeval ζ D + aeval ζ P * aeval ζ A by
    simpa [hζ.pow_eq_one] using congr(aeval ζ $hD)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((norm_mul_le_of_le le_rfl (h₁ D)).trans_eq (mul_one _)) ((norm_mul_le_of_le hP (h₁ A)).trans_eq (mul_one _)))

theorem norm_aeval_one_le (h₂ : 2 < p) {k m : ℕ} {P : ℤ_[p][X]}
    (h : ∀ ζ : PadicAlgCl p, ζ ^ p ^ (k + m) = 1 → ζ ^ p ^ k ≠ 1 → ‖aeval ζ P‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m) :
    ‖aeval (1 : PadicAlgCl p) P‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
  induction m generalizing P with
  | zero => exact norm_aeval_le_one norm_one.le P
  | succ m ih =>
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (k + m + 1))
    have h₀ : 0 < ‖(p : PadicAlgCl p)‖ := by simpa using hp.out.ne_zero
    obtain ⟨A, B, hP⟩ := exists_eq_of_norm_aeval_le h₂ hζ <| (h ζ hζ.pow_eq_one
      (hζ.pow_ne_one_of_pos_of_lt (NeZero.ne _) (Nat.pow_lt_pow_right hp.out.one_lt (by omega)))).trans
        (pow_le_of_le_one h₀.le (IsUltrametricDist.norm_natCast_le_one _ _) m.succ_ne_zero)
    have key {η : PadicAlgCl p} (hη : η ^ p ^ (k + m) = 1) :
        ‖aeval η P‖ ≤ ‖(p : PadicAlgCl p)‖ ^ (m + 1) ↔ ‖aeval η A‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by
      rw [show aeval η P = p * aeval η A by simp [hP, hη], norm_mul, pow_succ', mul_le_mul_iff_right₀ h₀]
    exact (key (one_pow _)).2 <| ih fun η hη hk => (key hη).1 <|
      h η (by rw [← add_assoc, pow_succ, pow_mul, hη, one_pow]) hk

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Growth
