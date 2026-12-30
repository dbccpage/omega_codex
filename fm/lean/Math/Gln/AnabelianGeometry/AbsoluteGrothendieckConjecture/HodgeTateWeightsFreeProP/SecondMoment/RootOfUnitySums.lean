import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem X_sub_one_pow_prime_pow_frobenius_congr (n : ℕ) :
    ∃ h : ℤ[X], (X - 1 : ℤ[X]) ^ (p ^ n) = (X ^ (p ^ n) - 1) + C (p : ℤ) * h := by
  have hd : C (p : ℤ) ∣ (X - 1 : ℤ[X]) ^ (p ^ n) - (X ^ (p ^ n) - 1) := by
    rw [C_dvd_iff_dvd_coeff]
    have hm : ((X - 1 : ℤ[X]) ^ (p ^ n) - (X ^ (p ^ n) - 1)).map (Int.castRingHom (ZMod p)) =
        0 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      rw [sub_pow_char_pow, one_pow, sub_self]
    intro i
    have h1 := congrArg (fun q => Polynomial.coeff q i) hm
    simp only [coeff_map, coeff_zero, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h1
  obtain ⟨h, hh⟩ := hd
  exact ⟨h, by rw [← hh]; ring⟩

theorem X_sub_one_pow_decomposition (n m : ℕ) :
    ∃ A B : ℤ[X], (X - 1 : ℤ[X]) ^ m =
      (X ^ (p ^ n) - 1) * A + C ((p : ℤ) ^ (m / p ^ n)) * B := by
  obtain ⟨h, hh⟩ := X_sub_one_pow_prime_pow_frobenius_congr p n
  have hm : m = p ^ n * (m / p ^ n) + m % p ^ n := (Nat.div_add_mod m (p ^ n)).symm
  obtain ⟨A, hA⟩ := sub_dvd_pow_sub_pow ((X ^ (p ^ n) - 1) + C (p : ℤ) * h) (C (p : ℤ) * h)
    (m / p ^ n)
  refine ⟨A * (X - 1) ^ (m % p ^ n), h ^ (m / p ^ n) * (X - 1) ^ (m % p ^ n), ?_⟩
  have e1 : ((X ^ (p ^ n) - 1) + C (p : ℤ) * h) ^ (m / p ^ n) =
      (C (p : ℤ) * h) ^ (m / p ^ n) + (X ^ (p ^ n) - 1) * A := by
    linear_combination hA
  conv_lhs => rw [hm, pow_add, pow_mul, hh, e1]
  rw [mul_pow, ← C_pow]
  ring

theorem aeval_norm_le {ζ : ℂ_[p]} (hζ : ‖ζ‖ ≤ 1) (B : ℤ[X]) : ‖aeval ζ B‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (by positivity)
    (pow_le_one₀ (norm_nonneg _) hζ)

theorem norm_prime_padicComplex₆ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  rw [map_natCast, PadicComplex.coe_natCast, Padic.norm_p] at h
  exact h

theorem norm_rootOfUnity_padicComplex {N : ℕ} (hN : 0 < N) {ζ : ℂ_[p]} (hζ : ζ ^ N = 1) : ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 h1

theorem root_sub_one_pow_eq_pow_mul_aeval (n m : ℕ) : ∃ B : ℤ[X], ∀ ζ : ℂ_[p], ζ ^ (p ^ n) = 1 →
    (ζ - 1) ^ m = (p : ℂ_[p]) ^ (m / p ^ n) * aeval ζ B := by
  obtain ⟨A, B, hAB⟩ := X_sub_one_pow_decomposition p n m
  refine ⟨B, fun ζ hζ => ?_⟩
  have := congrArg (aeval ζ) hAB
  simpa [hζ] using this

theorem norm_root_sub_one_pow_le_inv_pow_div (n m : ℕ) {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ n) = 1) :
    ‖(ζ - 1) ^ m‖ ≤ ((p : ℝ)⁻¹) ^ (m / p ^ n) := by
  obtain ⟨B, hB⟩ := root_sub_one_pow_eq_pow_mul_aeval p n m
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rw [hB ζ hζ, norm_mul, norm_pow, norm_prime_padicComplex₆]
  exact mul_le_of_le_one_right (by positivity)
    (aeval_norm_le p (norm_rootOfUnity_padicComplex p hN hζ).le B)

theorem sum_nthRootsFinset_pow_eq_ite {N : ℕ} (hN : 0 < N) {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω N) (e : ℕ) :
    ∑ ζ ∈ nthRootsFinset N (1 : ℂ_[p]), ζ ^ e = if N ∣ e then (N : ℂ_[p]) else 0 := by
  split_ifs with he
  · obtain ⟨c, rfl⟩ := he
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ_[p])), Finset.sum_const,
      hω.card_nthRootsFinset, nsmul_one]
    intro ζ hζ
    rw [mem_nthRootsFinset hN] at hζ
    rw [pow_mul, hζ, one_pow]
  · have h0 : ω ≠ 0 := hω.ne_zero hN.ne'
    have h1 : ω ^ e * ∑ ζ ∈ nthRootsFinset N (1 : ℂ_[p]), ζ ^ e =
        ∑ ζ ∈ nthRootsFinset N (1 : ℂ_[p]), ζ ^ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (ω * ·) (ω⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
      · intro ζ hζ
        rw [mem_nthRootsFinset hN] at hζ ⊢
        rw [mul_pow, hω.pow_eq_one, hζ, one_mul]
      · intro ζ hζ
        rw [mem_nthRootsFinset hN] at hζ ⊢
        rw [mul_pow, inv_pow, hω.pow_eq_one, hζ, inv_one, one_mul]
      · intro ζ _
        exact inv_mul_cancel_left₀ h0 ζ
      · intro ζ _
        exact mul_inv_cancel_left₀ h0 ζ
      · intro ζ _
        rw [mul_pow]
    have hne : ω ^ e ≠ 1 := fun h => he (hω.dvd_of_pow_eq_one e h)
    have h2 : (ω ^ e - 1) * ∑ ζ ∈ nthRootsFinset N (1 : ℂ_[p]), ζ ^ e = 0 := by
      rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

theorem orth_norm (n e : ℕ) :
    ‖((p : ℂ_[p]) ^ n)⁻¹ * ∑ ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), ζ ^ e‖ ≤ 1 := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  rw [sum_nthRootsFinset_pow_eq_ite p hN hω e]
  split_ifs
  · have : ((p : ℂ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rw [Nat.cast_pow, inv_mul_cancel₀ this, norm_one]
  · simp

theorem S1_norm (n m a : ℕ) :
    ‖((p : ℂ_[p]) ^ n)⁻¹ * ∑ ζ ∈ nthRootsFinset (p ^ n) (1 : ℂ_[p]), (ζ - 1) ^ m * (ζ ^ a)⁻¹‖ ≤
      ((p : ℝ)⁻¹) ^ (m / p ^ n) := by
  obtain ⟨B, hB⟩ := root_sub_one_pow_eq_pow_mul_aeval p n m
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  set R := nthRootsFinset (p ^ n) (1 : ℂ_[p])
  set D := B.natDegree + 1
  set E : ℕ → ℕ := fun i => i + a * (p ^ n - 1)
  have e1 : ∀ ζ ∈ R, (ζ - 1) ^ m * (ζ ^ a)⁻¹ =
      (p : ℂ_[p]) ^ (m / p ^ n) * ∑ i ∈ Finset.range D, (B.coeff i : ℂ_[p]) * ζ ^ E i := by
    intro ζ hζ
    rw [mem_nthRootsFinset hN] at hζ
    have hinv : (ζ ^ a)⁻¹ = ζ ^ (a * (p ^ n - 1)) := by
      refine (eq_inv_of_mul_eq_one_right ?_).symm
      rw [← pow_add]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      have : a + a * (p ^ n - 1) = p ^ n * a := by rw [hk]; simp; ring
      rw [this, pow_mul, hζ, one_pow]
    rw [hB ζ hζ, hinv, aeval_eq_sum_range, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, mul_assoc, ← pow_add]
  have e2 : ((p : ℂ_[p]) ^ n)⁻¹ * ∑ ζ ∈ R, (ζ - 1) ^ m * (ζ ^ a)⁻¹ =
      (p : ℂ_[p]) ^ (m / p ^ n) * ∑ i ∈ Finset.range D, (B.coeff i : ℂ_[p]) *
        (((p : ℂ_[p]) ^ n)⁻¹ * ∑ ζ ∈ R, ζ ^ E i) := by
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ζ _ => by ring
  rw [e2, norm_mul, norm_pow, norm_prime_padicComplex₆]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _)
    (orth_norm p n (E i))

theorem inv_pow_div_le_mul_rho_pow (n m : ℕ) :
    ((p : ℝ)⁻¹) ^ (m / p ^ n) ≤ p * AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius p n ^ m := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  set q := m / p ^ n
  set Dn : ℝ := (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1)
  have hD : (p : ℝ) ^ n ≤ Dn := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have : (1 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    calc (p : ℝ) ^ n = (p : ℝ) ^ n * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ n * ((p : ℝ) * ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = Dn := by simp only [Dn]; ring
  have hDpos : 0 < Dn := lt_of_lt_of_le (by positivity) hD
  have hm : (m : ℝ) < ((q : ℝ) + 1) * (p : ℝ) ^ n := by
    have := Nat.lt_mul_div_succ m hN
    have h2 : ((m : ℕ) : ℝ) < ((p ^ n * (q + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  have hm2 : (m : ℝ) / Dn ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hDpos]
    nlinarith
  have lhs : ((p : ℝ)⁻¹) ^ q = (p : ℝ) ^ (-(q : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp0.le]
  have rhs : (p : ℝ) * AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius p n ^ m =
      (p : ℝ) ^ (1 + (-(1 : ℝ) / Dn) * (m : ℝ)) := by
    unfold AbsoluteGrothendieck.SenDataFromTilt.Stmt.torsionPointRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, Real.rpow_add hp0, Real.rpow_one]
  rw [lhs, rhs]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  have : (-(1 : ℝ) / Dn) * (m : ℝ) = -((m : ℝ) / Dn) := by ring
  rw [this]
  linarith

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
