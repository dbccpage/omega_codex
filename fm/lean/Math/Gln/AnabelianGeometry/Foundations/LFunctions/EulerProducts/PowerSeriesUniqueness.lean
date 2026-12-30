import Mathlib

noncomputable section

open PowerSeries

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def powerSumSeries {R : Type} [CommRing R] (B : Multiset R) : PowerSeries R :=
  PowerSeries.mk fun m => if m = 0 then 0 else (B.map fun b => b ^ m).sum

def prodOneSubSeries {R : Type} [CommRing R] (B : Multiset R) : PowerSeries R :=
  (B.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod

theorem coeff_X_mul_deriv {R : Type} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative (R := R) F) = (n : R) * coeff n F := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem powerSeries_eq_of_logDeriv_eq {R : Type} [Field R] [CharZero R] (F G W : PowerSeries R)
    (hW : constantCoeff W = 0) (hF : X * derivative (R := R) F = F * W)
    (hG : X * derivative (R := R) G = G * W) (h0 : constantCoeff F = constantCoeff G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h0
    · have e1 := congrArg (coeff n) hF
      have e2 := congrArg (coeff n) hG
      rw [coeff_X_mul_deriv, coeff_mul] at e1 e2
      have hn' : (n : R) ≠ 0 := by exact_mod_cast hn.ne'
      apply mul_left_cancel₀ hn'
      rw [e1, e2]
      apply Finset.sum_congr rfl
      intro p hp
      rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · rw [h2, coeff_zero_eq_constantCoeff_apply, hW]; simp
      · rw [ih p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)]

theorem V_cons {R : Type} [CommRing R] (b : R) (B : Multiset R) :
    powerSumSeries (b ::ₘ B) = powerSumSeries {b} + powerSumSeries B := by
  ext n
  simp only [powerSumSeries, coeff_mk, map_add, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  split_ifs <;> simp

theorem one_sub_mul_powerSumSeries_singleton {R : Type} [CommRing R] (b : R) :
    (1 - C b * X) * powerSumSeries {b} = C b * X := by
  ext n
  rcases n with _ | n
  · simp [powerSumSeries]
  · rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul,
      coeff_X]
    rcases n with _ | n
    · simp [powerSumSeries]
    · simp [powerSumSeries, pow_succ]
      ring

theorem constantCoeff_prodOneSubSeries {R : Type} [CommRing R] (B : Multiset R) : constantCoeff (prodOneSubSeries B) = 1 := by
  induction B using Multiset.induction_on with
  | empty => simp [prodOneSubSeries]
  | cons b B ih =>
    simp only [prodOneSubSeries, Multiset.map_cons, Multiset.prod_cons, map_mul] at ih ⊢
    rw [ih]; simp

theorem X_mul_derivative_prodOneSubSeries {R : Type} [CommRing R] (B : Multiset R) :
    X * derivative (R := R) (prodOneSubSeries B) = prodOneSubSeries B * -powerSumSeries B := by
  induction B using Multiset.induction_on with
  | empty =>
    have h0 : powerSumSeries (0 : Multiset R) = 0 := by ext n; simp [powerSumSeries]
    simp [prodOneSubSeries, h0]
  | cons b B ih =>
    have hQ : prodOneSubSeries (b ::ₘ B) = (1 - C b * X) * prodOneSubSeries B := by
      simp [prodOneSubSeries]
    have hD : derivative (R := R) ((1 - C b * X) * prodOneSubSeries B) =
        (1 - C b * X) * derivative (R := R) (prodOneSubSeries B) - C b * prodOneSubSeries B := by
      rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
    rw [hQ, hD, V_cons]
    linear_combination (1 - C b * X) * ih + prodOneSubSeries B * one_sub_mul_powerSumSeries_singleton b

theorem powerSeries_eq_iff_logDeriv_eq {R : Type} [Field R] [CharZero R] (L S : PowerSeries R)
    (hL0 : constantCoeff L = 1)
    (hL : X * derivative (R := R) L = L * S) (Bp Bm : Multiset R) :
    S = powerSumSeries Bm - powerSumSeries Bp ↔ L * prodOneSubSeries Bm = prodOneSubSeries Bp := by
  have hF : X * derivative (R := R) (L * prodOneSubSeries Bm) = (L * prodOneSubSeries Bm) * (S - powerSumSeries Bm) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination L * X_mul_derivative_prodOneSubSeries Bm + prodOneSubSeries Bm * hL
  have hG := X_mul_derivative_prodOneSubSeries Bp
  constructor
  · intro hS
    apply powerSeries_eq_of_logDeriv_eq _ _ (-powerSumSeries Bp)
    · simp [powerSumSeries]
    · rw [hF, hS]; ring
    · exact hG
    · rw [map_mul, hL0, constantCoeff_prodOneSubSeries, constantCoeff_prodOneSubSeries]; simp
  · intro hE
    have hne : L * prodOneSubSeries Bm ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      rw [map_mul, hL0, constantCoeff_prodOneSubSeries] at this; simp at this
    have h2 : (L * prodOneSubSeries Bm) * (S - powerSumSeries Bm) = (L * prodOneSubSeries Bm) * -powerSumSeries Bp := by
      rw [← hF, hE, hG]
    have h3 := mul_left_cancel₀ hne h2
    linear_combination h3

end FunctionFieldLFunctionRoots
end G
end PadicSections
