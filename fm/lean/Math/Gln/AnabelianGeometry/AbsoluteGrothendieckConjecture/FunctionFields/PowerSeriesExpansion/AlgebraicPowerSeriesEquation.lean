import Mathlib

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open Polynomial
noncomputable section
variable {k : Type} [Field k]

abbrev evalAtPowerSeries (φ : PowerSeries k) : k[X][X] →+* PowerSeries k := eval₂RingHom coeToPowerSeries.ringHom φ

theorem exists_annihilating_polynomial_derivative_ne_zero [CharZero k] (φ : PowerSeries k) (h : ∃ P : k[X][X], P ≠ 0 ∧ evalAtPowerSeries φ P = 0) :
    ∃ P : k[X][X], evalAtPowerSeries φ P = 0 ∧ evalAtPowerSeries φ (derivative P) ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : k[X][X], P ≠ 0 ∧ evalAtPowerSeries φ P = 0 ∧ P.natDegree = n := by
    obtain ⟨P, h1, h2⟩ := h
    exact ⟨_, P, h1, h2, rfl⟩
  obtain ⟨P, h1, h2, h3⟩ := Nat.find_spec hex
  have h4 : P.natDegree ≠ 0 := fun h0 => by
    rw [eq_C_of_natDegree_eq_zero h0] at h1 h2
    rw [coe_eval₂RingHom, eval₂_C] at h2
    have h6 : P.coeff 0 = 0 := Polynomial.coe_eq_zero_iff.mp h2
    exact h1 (by rw [h6, map_zero])
  refine ⟨P, h2, fun h5 => Nat.find_min hex (m := (derivative P).natDegree) ?_ ⟨_, fun h6 => ?_, h5, rfl⟩⟩
  · rw [← h3]
    exact natDegree_derivative_lt h4
  · exact h4 (derivative_eq_zero.mp h6)

theorem X_pow_dvd_of_X_pow_dvd_coe_powerSeries {q : k[X]} {n : ℕ} (h : PowerSeries.X ^ n ∣ (q : PowerSeries k)) : X ^ n ∣ q :=
  X_pow_dvd_iff.mpr fun d hd => by
    rw [← Polynomial.coeff_coe]
    exact PowerSeries.X_pow_dvd_iff.mp h d hd

theorem exists_algebraic_powerSeries_fixedPoint_equation (φ : PowerSeries k) (P : k[X][X]) (h0 : evalAtPowerSeries φ P = 0) (h1 : evalAtPowerSeries φ (derivative P) ≠ 0) :
    ∃ (A : k[X]) (m : ℕ) (χ : PowerSeries k) (R : k[X][X]),
      φ = (A : PowerSeries k) + PowerSeries.X ^ m * χ ∧ χ = PowerSeries.X * evalAtPowerSeries χ R := by
  set m := (evalAtPowerSeries φ (derivative P)).order.toNat with hm
  obtain ⟨w, hw⟩ : PowerSeries.X ^ m ∣ evalAtPowerSeries φ (derivative P) := PowerSeries.X_pow_order_dvd
  have hw0 : PowerSeries.constantCoeff w ≠ 0 := by
    have h2 := PowerSeries.coeff_order h1
    rw [← hm, hw] at h2
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul w m 0, zero_add]
  set A := PowerSeries.trunc (m + 2) φ with hA
  obtain ⟨χ1, hχ1⟩ : PowerSeries.X ^ (m + 2) ∣ φ - (A : PowerSeries k) := PowerSeries.X_pow_dvd_iff.mpr fun d hd => by
    rw [map_sub, Polynomial.coeff_coe, hA, PowerSeries.coeff_trunc, if_pos hd, sub_self]
  set χ := PowerSeries.X * χ1 with hχ
  set h := PowerSeries.X ^ (m + 1) * χ with hh
  have hφ : φ = (A : PowerSeries k) + h := by rw [hh, hχ]; linear_combination hχ1
  set T := P.comp (X + C A) with hT
  have hTh : evalAtPowerSeries h T = 0 := by
    rw [hT, coe_eval₂RingHom, eval₂_comp, eval₂_add, eval₂_X, eval₂_C, add_comm]
    rw [hφ] at h0
    exact h0
  have hT1 : ((T.coeff 1 : k[X]) : PowerSeries k) = evalAtPowerSeries (A : PowerSeries k) (derivative P) := by
    rw [hT, ← taylor_apply, taylor_coeff_one, coe_eval₂RingHom]
    exact (eval₂_at_apply coeToPowerSeries.ringHom A).symm
  obtain ⟨y, hy⟩ : φ - (A : PowerSeries k) ∣ evalAtPowerSeries φ (derivative P) - evalAtPowerSeries (A : PowerSeries k) (derivative P) := by
    rw [coe_eval₂RingHom, coe_eval₂RingHom, eval₂_eq_eval_map, eval₂_eq_eval_map]
    exact sub_dvd_eval_sub _ _ _
  have hT2 : ((T.coeff 1 : k[X]) : PowerSeries k) = PowerSeries.X ^ m * (w - PowerSeries.X ^ 2 * χ1 * y) := by
    rw [hT1]
    rw [hχ1, hw] at hy
    linear_combination -hy
  obtain ⟨w', hw'⟩ := X_pow_dvd_of_X_pow_dvd_coe_powerSeries (Dvd.intro _ hT2.symm)
  have hXm : ∀ n : ℕ, (PowerSeries.X : PowerSeries k) ^ n ≠ 0 := fun n => pow_ne_zero n PowerSeries.X_ne_zero
  have hw1 : (w' : PowerSeries k) = w - PowerSeries.X ^ 2 * χ1 * y := by
    rw [hw', Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hT2
    exact mul_left_cancel₀ (hXm m) hT2
  have hw2 : w'.coeff 0 ≠ 0 := by
    rw [← Polynomial.coeff_coe, hw1]
    simpa using hw0
  have hw3 : (w' : PowerSeries k) = PowerSeries.X * ((w'.divX : k[X]) : PowerSeries k) + PowerSeries.C (w'.coeff 0) := by
    conv_lhs => rw [← X_mul_divX_add w']
    rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C]
  set U := T.divX.divX.comp (C (X ^ (m + 1)) * X) with hU
  have hUe : evalAtPowerSeries χ U = evalAtPowerSeries h T.divX.divX := by
    rw [hU, coe_eval₂RingHom, eval₂_comp, eval₂_mul, eval₂_X, eval₂_C, coe_eval₂RingHom, hh]
    simp
  have hE : ((T.coeff 0 : k[X]) : PowerSeries k) + h * ((T.coeff 1 : k[X]) : PowerSeries k) + h ^ 2 * evalAtPowerSeries χ U = 0 := by
    rw [← X_mul_divX_add T, ← X_mul_divX_add T.divX, coeff_divX] at hTh
    simp only [map_add, map_mul, coe_eval₂RingHom, eval₂_X, eval₂_C, coeToPowerSeries.ringHom_apply] at hTh
    rw [hUe, coe_eval₂RingHom]
    linear_combination hTh
  rw [hT2, ← hw1] at hE
  obtain ⟨B, hB⟩ := X_pow_dvd_of_X_pow_dvd_coe_powerSeries (q := T.coeff 0) (n := 2 * m + 2)
    ⟨-(χ1 * (w' : PowerSeries k) + χ ^ 2 * evalAtPowerSeries χ U), by rw [hh] at hE; rw [hχ] at hE ⊢; linear_combination hE⟩
  rw [hB, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, hh] at hE
  have hF : PowerSeries.X * (B : PowerSeries k) + χ * (w' : PowerSeries k) + PowerSeries.X * χ ^ 2 * evalAtPowerSeries χ U = 0 :=
    mul_left_cancel₀ (hXm (2 * m + 1)) (by linear_combination hE)
  refine ⟨A, m + 1, χ, C (C (-(w'.coeff 0)⁻¹)) * (C B + C w'.divX * X + X ^ 2 * U), hφ, ?_⟩
  have hc : (PowerSeries.C (w'.coeff 0)⁻¹ : PowerSeries k) * PowerSeries.C (w'.coeff 0) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hw2, map_one]
  rw [map_mul, map_add, map_add, map_mul, map_mul, map_pow]
  simp only [coe_eval₂RingHom, eval₂_X, eval₂_C, coeToPowerSeries.ringHom_apply, Polynomial.coe_C, map_neg,
    Polynomial.coe_neg, eval₂_neg] at hF ⊢
  rw [hw3] at hF
  linear_combination PowerSeries.C (w'.coeff 0)⁻¹ * hF - χ * hc
end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
