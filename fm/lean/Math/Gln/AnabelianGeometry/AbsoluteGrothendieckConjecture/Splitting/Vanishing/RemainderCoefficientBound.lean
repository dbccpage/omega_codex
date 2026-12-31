import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Vanishing.PowerRemainders

namespace AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
open AbsoluteGrothendieck.SenDataFromTilt.Stmt
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem C_prime_dvd_X_sub_one_pow_sub (k : ℕ) :
    Polynomial.C (p : ℤ_[p]) ∣ (Polynomial.X - 1 : Polynomial ℤ_[p]) ^ p ^ k - (Polynomial.X ^ p ^ k - 1) := by
  have hI : Ideal.span {Polynomial.C (p : ℤ_[p])} = Ideal.map Polynomial.C (Ideal.span {(p : ℤ_[p])}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← Ideal.mem_span_singleton, hI, Ideal.mem_map_C_iff]
  intro n
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, ← Polynomial.coeff_map]
  have : ((Polynomial.X - 1 : Polynomial ℤ_[p]) ^ p ^ k - (Polynomial.X ^ p ^ k - 1)).map PadicInt.toZMod = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [sub_pow_char_pow, one_pow, sub_self]
  rw [this, Polynomial.coeff_zero]

theorem add_mul_mul_add_sub_eq_mul {R : Type*} [CommRing R] (ω c c' D s q : R) :
    (ω + c * D) * (c' * s + ω * q) - c' * c * (D * s) = ω * ((c' * s + ω * q) + c * D * q) := by ring

theorem subOnePowRemainder_eq_C_pow_mul (k j : ℕ) :
    ∃ s : Polynomial ℤ_[p], subOnePowRemainder p k j = Polynomial.C ((p : ℤ_[p]) ^ (j / p ^ k)) * s := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j < p ^ k
  · exact ⟨subOnePowRemainder p k j, by rw [Nat.div_eq_of_lt hj]; simp⟩
  · push Not at hj
    have hn : 0 < p ^ k := pow_pos hp.out.pos k
    obtain ⟨s, hs⟩ := ih (j - p ^ k) (Nat.sub_lt (lt_of_lt_of_le hn hj) hn)
    obtain ⟨D, hD⟩ := C_prime_dvd_X_sub_one_pow_sub (p := p) k
    refine ⟨(D * s) %ₘ (Polynomial.X ^ p ^ k - 1), ?_⟩
    have hdiv : j / p ^ k = (j - p ^ k) / p ^ k + 1 := Nat.div_eq_sub_div hn hj
    unfold subOnePowRemainder at hs ⊢
    rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul]
    apply Polynomial.modByMonic_eq_of_dvd_sub (monic_X_pow_prime_pow_sub_one k)
    have e1 : (Polynomial.X - 1 : Polynomial ℤ_[p]) ^ j =
        (Polynomial.X - 1) ^ p ^ k * (Polynomial.X - 1) ^ (j - p ^ k) := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    have e2 : (Polynomial.X - 1 : Polynomial ℤ_[p]) ^ p ^ k =
        (Polynomial.X ^ p ^ k - 1) + Polynomial.C (p : ℤ_[p]) * D := by rw [← hD]; ring
    have e3 := Polynomial.modByMonic_add_div ((Polynomial.X - 1 : Polynomial ℤ_[p]) ^ (j - p ^ k))
      (Polynomial.X ^ p ^ k - 1)
    rw [hs] at e3
    rw [e1, e2, ← e3, hdiv, pow_succ, Polynomial.C_mul]
    exact ⟨_, add_mul_mul_add_sub_eq_mul _ _ _ _ _ _⟩

theorem norm_coeff_subOnePowRemainder_le (k j i : ℕ) : ‖(subOnePowRemainder p k j).coeff i‖ ≤ ((p : ℝ)⁻¹) ^ (j / p ^ k) := by
  obtain ⟨s, hs⟩ := subOnePowRemainder_eq_C_pow_mul (p := p) k j
  rw [hs, Polynomial.coeff_C_mul, norm_mul, norm_pow, PadicInt.norm_p]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem inv_prime_pow_div_le_mul_radius_pow (k j : ℕ) : ((p : ℝ)⁻¹) ^ (j / p ^ k) ≤ p * torsionPointRadius p k ^ j := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnN : 0 < p ^ k := pow_pos hp.out.pos k
  have hn : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hnN
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hpp : (1 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  have hD : ((p ^ k : ℕ) : ℝ) ≤ (p : ℝ) ^ (k + 1) * ((p : ℝ) - 1) := by
    push_cast
    calc (p : ℝ) ^ k = (p : ℝ) ^ k * 1 := by ring
      _ ≤ (p : ℝ) ^ k * ((p : ℝ) * ((p : ℝ) - 1)) := by gcongr
      _ = (p : ℝ) ^ (k + 1) * ((p : ℝ) - 1) := by ring
  have hD0 : (0 : ℝ) < (p : ℝ) ^ (k + 1) * ((p : ℝ) - 1) := lt_of_lt_of_le hn hD
  have hrho : torsionPointRadius p k ^ j = (p : ℝ) ^ (-(j : ℝ) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1))) := by
    unfold torsionPointRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  have hl : ((p : ℝ)⁻¹) ^ (j / p ^ k) = (p : ℝ) ^ (-((j / p ^ k : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hp0.le, Real.rpow_natCast, inv_pow]
  rw [hrho, hl]
  have e : (p : ℝ) * (p : ℝ) ^ (-(j : ℝ) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1))) =
      (p : ℝ) ^ (1 + -(j : ℝ) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1))) := by
    rw [Real.rpow_add hp0, Real.rpow_one]
  rw [e]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have h1 : (j : ℝ) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1)) ≤ (j : ℝ) / ((p ^ k : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hn hD
  have h2 : (j : ℝ) / ((p ^ k : ℕ) : ℝ) < ((j / p ^ k : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hn]
    have := Nat.lt_mul_div_succ j hnN
    have h3 : (j : ℝ) < ((p ^ k : ℕ) : ℝ) * (((j / p ^ k : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have h4 : -(j : ℝ) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1)) =
      -((j : ℝ) / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1))) := by ring
  rw [h4]
  linarith

end
end AbsoluteGrothendieck.WeightTowerSplitting.WeightVanishing
