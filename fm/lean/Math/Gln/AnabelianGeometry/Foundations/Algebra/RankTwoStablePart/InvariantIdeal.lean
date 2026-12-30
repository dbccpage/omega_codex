import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.FrobeniusPower

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial

theorem contract_X_sub_C_pow_mul_pow {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (f : ℕ) (hf : 1 ≤ f)
    (r : R) (hr : r ^ (p ^ f) = r) (κ : ℕ) (hz : (p : R) ^ κ = 0) (G Q : R[X]) :
    contract (p ^ f) ((G * (X - C r) ^ (p ^ f - 1)) ^ (p ^ f) ^ (κ - 1) * ((X - C r) ^ (p ^ f) ^ (κ - 1) * Q)) =
      (X - C r) ^ (p ^ f) ^ (κ - 1) * contract (p ^ f) (G ^ (p ^ f) ^ (κ - 1) * Q) := by
  have hq : p ^ f ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hq1 : 1 ≤ p ^ f := Nat.one_le_iff_ne_zero.mpr hq
  have hz' : (p : R) ^ (f * (κ - 1) + 1) = 0 := by
    rcases Nat.eq_zero_or_pos κ with h0 | h0
    · subst h0
      rw [pow_zero] at hz
      calc (p : R) ^ (f * (0 - 1) + 1) = 1 * (p : R) ^ (f * (0 - 1) + 1) := by ring
        _ = 0 := by rw [hz, zero_mul]
    · have h1 : κ - 1 ≤ f * (κ - 1) := Nat.le_mul_of_pos_left _ hf
      have : κ ≤ f * (κ - 1) + 1 := by omega
      rw [← Nat.sub_add_cancel this, pow_add, hz, mul_zero]
  have hs : (p ^ f) ^ (κ - 1) = p ^ (f * (κ - 1)) := (pow_mul p f (κ - 1)).symm
  have hF : ((X - C r) ^ (p ^ f)) ^ (p ^ f) ^ (κ - 1) = (X ^ (p ^ f) - C r) ^ (p ^ f) ^ (κ - 1) := by
    rw [hs]; exact X_sub_C_pow_pow_eq_of_prime_pow_eq_zero p f r hr (f * (κ - 1)) hz'
  have e1 : (X - C r : R[X]) ^ (p ^ f) = (X - C r) * (X - C r) ^ (p ^ f - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq1]
  have key : (G * (X - C r) ^ (p ^ f - 1)) ^ (p ^ f) ^ (κ - 1) * ((X - C r) ^ (p ^ f) ^ (κ - 1) * Q) =
      G ^ (p ^ f) ^ (κ - 1) * Q * expand R (p ^ f) ((X - C r) ^ (p ^ f) ^ (κ - 1)) := by
    rw [map_pow, map_sub, expand_C, expand_X, ← hF, e1, mul_pow, mul_pow]
    ring
  rw [key, contract_mul_expand hq, mul_comm]

end Hzk
end G
end PadicSections
