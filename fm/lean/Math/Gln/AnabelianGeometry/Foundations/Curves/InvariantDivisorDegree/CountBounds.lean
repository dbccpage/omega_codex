import Gln.AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.PairInjection

noncomputable section

namespace PadicSections
namespace G
namespace SchmidtCountBounds

theorem low (Q g h c m : ℕ) (hQ : 2 ≤ Q) (hh : 1 ≤ h) (hm : g ≤ m)
    (e : (c : ℤ) * ((Q : ℤ) - 1) = (h : ℤ) * ((Q : ℤ) ^ (m + 1 - g) - 1)) :
    0 < c ∧ (Q : ℤ) ^ m ≤ (c : ℤ) * (Q : ℤ) ^ g := by
  have hE : m + 1 - g = (m - g) + 1 := by omega
  rw [hE, pow_succ] at e
  have hu : (1 : ℤ) ≤ (Q : ℤ) ^ (m - g) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
  have hQ' : (2 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hcu : (Q : ℤ) ^ (m - g) ≤ c := by
    generalize (Q : ℤ) ^ (m - g) = u at e hu ⊢
    have h1 : u * ((Q : ℤ) - 1) ≤ c * ((Q : ℤ) - 1) := by
      rw [e]
      have h2 : 0 ≤ u * (Q : ℤ) - 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hh') h2]
    exact le_of_mul_le_mul_right h1 (by linarith)
  refine ⟨by exact_mod_cast (lt_of_lt_of_le (by norm_num) (hu.trans hcu) : (0 : ℤ) < c), ?_⟩
  have hpow : (Q : ℤ) ^ m = (Q : ℤ) ^ (m - g) * (Q : ℤ) ^ g := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hcu (pow_nonneg (by omega) _)

theorem up (Q g h c r n : ℕ) (hQ : 2 ≤ Q) (hr : 1 ≤ r) (hh : 1 ≤ h) (hn : g ≤ n)
    (e : (c : ℤ) * ((Q : ℤ) ^ r - 1) = (h : ℤ) * (((Q : ℤ) ^ r) ^ (n + 1 - g) - 1)) :
    0 < c ∧ (c : ℤ) ≤ (h : ℤ) * (Q : ℤ) ^ r * (Q : ℤ) ^ (r * n) := by
  have hQ' : (2 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hP : (2 : ℤ) ≤ (Q : ℤ) ^ r :=
    hQ'.trans (le_self_pow₀ (by omega) (by omega))
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hE : n + 1 - g = (n - g) + 1 := by omega
  have hv1 : (1 : ℤ) ≤ ((Q : ℤ) ^ r) ^ (n - g) := one_le_pow₀ (by omega)
  have hv2 : ((Q : ℤ) ^ r) ^ (n - g) ≤ ((Q : ℤ) ^ r) ^ n := pow_le_pow_right₀ (by omega) (by omega)
  have hrn : ((Q : ℤ) ^ r) ^ n = (Q : ℤ) ^ (r * n) := by rw [← pow_mul]
  rw [hE, pow_succ] at e
  rw [← hrn]
  generalize (Q : ℤ) ^ r = P at e hP hv1 hv2 ⊢
  generalize P ^ (n - g) = v at e hv1 hv2
  have hR : 0 < (h : ℤ) * (v * P - 1) := mul_pos (by linarith) (by nlinarith)
  have hc0 : (c : ℤ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e; linarith
  refine ⟨Nat.pos_of_ne_zero (by exact_mod_cast hc0), ?_⟩
  have s1 : (c : ℤ) ≤ c * (P - 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  have s2 : (h : ℤ) * (v * P - 1) ≤ h * (P ^ n * P) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have s3 : (h : ℤ) * (P ^ n * P) = h * P * P ^ n := by ring
  linarith

end SchmidtCountBounds
end G
end PadicSections
