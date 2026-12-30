import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.LogarithmicDerivative

namespace PadicSections
namespace G
namespace PowerSeriesDlog

open PowerSeries

variable {R : Type} [CommRing R]

noncomputable def oneSubCMulXPowUnit (y : R) (f : ℕ) : (PowerSeries R)ˣ :=
  if h : f = 0 then 1 else
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [h]) :
      IsUnit (1 - C y * X ^ f : PowerSeries R)).unit

theorem oneSubCMulXPowUnit_val (y : R) {f : ℕ} (hf : f ≠ 0) :
    (oneSubCMulXPowUnit y f : PowerSeries R) = 1 - C y * X ^ f := by
  simp [oneSubCMulXPowUnit, hf]

noncomputable def eulerFactorGeometricSeries (y : R) (f : ℕ) : PowerSeries R :=
  mk fun j => if j ≠ 0 ∧ f ∣ j then (f : R) * y ^ (j / f) else 0

theorem eulerFactorGeometricSeries_mul (y : R) {f : ℕ} (hf : f ≠ 0) :
    eulerFactorGeometricSeries y f * (1 - C y * X ^ f) = C ((f : R) * y) * X ^ f := by
  ext j
  have e1 : eulerFactorGeometricSeries y f * (1 - C y * X ^ f) = eulerFactorGeometricSeries y f - (eulerFactorGeometricSeries y f * C y) * X ^ f := by ring
  rw [e1, map_sub, coeff_mul_X_pow', coeff_C_mul_X_pow]
  simp only [eulerFactorGeometricSeries, coeff_mk, coeff_mul_C]
  by_cases hd : f ∣ j
  · obtain ⟨k, rfl⟩ := hd
    rcases k with _ | k
    · simp [hf, Ne.symm hf]
    · have hle : f ≤ f * (k + 1) := Nat.le_mul_of_pos_right f (by omega)
      rw [if_pos hle]
      have hsub : f * (k + 1) - f = f * k := by rw [Nat.mul_succ]; omega
      rw [hsub]
      rcases k with _ | k
      · simp [hf, Nat.div_self (Nat.pos_of_ne_zero hf)]
      · have hne : f * (k + 1 + 1) ≠ f := by
          intro h
          have : f * (k + 1 + 1) = f * 1 := by rw [h, mul_one]
          have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf) this
          omega
        rw [if_neg hne]
        have hpos : 0 < f := Nat.pos_of_ne_zero hf
        simp only [Nat.mul_div_cancel_left _ hpos, ne_eq, mul_eq_zero, hf, false_or,
          Nat.add_one_ne_zero, not_false_eq_true, dvd_mul_right, and_self, if_true]
        ring
  · have h1 : ¬ (j ≠ 0 ∧ f ∣ j) := fun h => hd h.2
    rw [if_neg h1]
    have h2 : j ≠ f := fun h => hd (h ▸ dvd_refl f)
    rw [if_neg h2]
    split_ifs with h3 h4
    · exfalso; apply hd; have := h4.2; rwa [Nat.dvd_sub_iff_left h3 (dvd_refl f)] at this
    · simp
    · simp

theorem X_mul_deriv (y : R) {f : ℕ} (hf : f ≠ 0) :
    X * derivative (R := R) (C y * X ^ f) = C ((f : R) * y) * X ^ f := by
  ext n
  rcases n with _ | n
  · simp [hf]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases h : n + 1 = f
    · subst h; simp; ring
    · rw [if_neg h, if_neg h, zero_mul]

theorem dlog_inv_oneSubCMulXPowUnit (y : R) {f : ℕ} (hf : f ≠ 0) :
    dlog (oneSubCMulXPowUnit y f)⁻¹ = eulerFactorGeometricSeries y f := by
  rw [dlog_inv]
  unfold dlog
  set U := oneSubCMulXPowUnit y f with hUdef
  have hU : (U : PowerSeries R) = 1 - C y * X ^ f := oneSubCMulXPowUnit_val y hf
  have hd : X * derivative (R := R) (U : PowerSeries R) = - (C ((f : R) * y) * X ^ f) := by
    rw [hU, map_sub, Derivation.map_one_eq_zero, zero_sub, mul_neg, X_mul_deriv y hf]
  have hg : eulerFactorGeometricSeries y f * (U : PowerSeries R) = C ((f : R) * y) * X ^ f := by rw [hU, eulerFactorGeometricSeries_mul y hf]
  rw [hd, ← hg, neg_mul, neg_neg, mul_assoc, U.mul_inv, mul_one]

end PowerSeriesDlog
end G
end PadicSections

namespace PadicSections
namespace G
namespace PowerSeriesDlog

open PowerSeries

variable {R : Type} [CommRing R]

theorem cc_inv_of (H : (PowerSeries R)ˣ) (hH : constantCoeff (H : PowerSeries R) = 1) :
    constantCoeff ((H⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
  have h := congrArg (constantCoeff (R := R)) H.mul_inv
  rw [map_mul, hH, one_mul, map_one] at h
  exact h

theorem coeff_eq_of_coeff_dlog_eq [IsDomain R] [CharZero R] (G H : (PowerSeries R)ˣ)
    (hG : constantCoeff (G : PowerSeries R) = 1) (hH : constantCoeff (H : PowerSeries R) = 1)
    (M : ℕ) (hD : ∀ j ≤ M, coeff j (dlog G) = coeff j (dlog H)) :
    ∀ j ≤ M, coeff j (G : PowerSeries R) = coeff j (H : PowerSeries R) := by
  set Q := G * H⁻¹ with hQdef
  have hQd : ∀ j ≤ M, coeff j (dlog Q) = 0 := by
    intro j hj
    rw [hQdef, dlog_mul, dlog_inv, map_add, map_neg, hD j hj, add_neg_cancel]
  have hdiv : X ^ (M + 1) ∣ dlog Q := X_pow_dvd_iff.mpr (fun j hj => hQd j (by omega))
  have hXd : X * derivative (R := R) (Q : PowerSeries R) = dlog Q * (Q : PowerSeries R) := by
    unfold dlog
    rw [mul_assoc _ ((Q⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), Units.inv_mul, mul_one]
  have hdiv2 : X ^ (M + 1) ∣ X * derivative (R := R) (Q : PowerSeries R) := by
    rw [hXd]; exact dvd_mul_of_dvd_left hdiv _
  have hQc : ∀ j, 1 ≤ j → j ≤ M → coeff j (Q : PowerSeries R) = 0 := by
    intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h3 := X_pow_dvd_iff.mp hdiv2 (i + 1) (by omega)
    rw [coeff_succ_X_mul, coeff_derivative] at h3
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (by exact_mod_cast Nat.succ_ne_zero i)
  have hQ0 : constantCoeff (Q : PowerSeries R) = 1 := by
    rw [hQdef, Units.val_mul, map_mul, hG, cc_inv_of H hH, one_mul]
  have hQ1 : X ^ (M + 1) ∣ (Q : PowerSeries R) - 1 := by
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rcases j with _ | j
    · rw [map_sub, coeff_zero_eq_constantCoeff_apply, hQ0, coeff_one]; simp
    · rw [map_sub, hQc (j + 1) (by omega) (by omega), coeff_one]; simp
  have hGH : (G : PowerSeries R) - (H : PowerSeries R) = ((Q : PowerSeries R) - 1) * (H : PowerSeries R) := by
    rw [hQdef, sub_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, one_mul]
  intro j hj
  have h4 := X_pow_dvd_iff.mp (show X ^ (M + 1) ∣ (G : PowerSeries R) - (H : PowerSeries R) from
    hGH ▸ dvd_mul_of_dvd_left hQ1 _) j (by omega)
  rwa [map_sub, sub_eq_zero] at h4

end PowerSeriesDlog
end G
end PadicSections
