import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.Defs

noncomputable section

namespace PadicSections
namespace G

open Finset

theorem grdOneK1Eig_holds : AutomorphismRootOfUnityEigenvector := by
  intro K E _ _ _ m ζ₀ hζ hm σ x hσm hσx
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (by simp)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set ω := ζ₀⁻¹ with hω
  have hζ0 : ζ₀ ≠ 0 := hζ.ne_zero hm0
  have hωm : ω ^ (m' + 1) = 1 := by rw [hω, inv_pow, hζ.pow_eq_one, inv_one]
  have hζω : ∀ j, ζ₀ ^ j * ω ^ j = 1 := fun j => by rw [← mul_pow, hω, mul_inv_cancel₀ hζ0, one_pow]
  let y : ℕ → E := fun j => ∑ i ∈ range (m' + 1), algebraMap K E (ω ^ (i * j)) * (σ ^ i) x
  have hσpow : ∀ i, σ ((σ ^ i) x) = (σ ^ (i + 1)) x := fun i => by
    rw [pow_succ', AlgEquiv.mul_apply]
  have heig : ∀ j, σ (y j) = algebraMap K E (ζ₀ ^ j) * y j := by
    intro j
    simp only [y, map_sum, map_mul, AlgEquiv.commutes, hσpow, Finset.mul_sum]
    rw [sum_range_succ, sum_range_succ' _ m']
    have hlast : algebraMap K E (ω ^ (m' * j)) * (σ ^ (m' + 1)) x =
        algebraMap K E (ζ₀ ^ j) * (algebraMap K E (ω ^ (0 * j)) * (σ ^ 0) x) := by
      rw [hσm, zero_mul, pow_zero, map_one, one_mul, pow_zero, AlgEquiv.one_apply]
      congr 1
      congr 1
      have : ω ^ (m' * j) * ω ^ j = 1 := by
        rw [← pow_add, show m' * j + j = (m' + 1) * j by ring, pow_mul, hωm, one_pow]
      calc ω ^ (m' * j) = ω ^ (m' * j) * (ζ₀ ^ j * ω ^ j) := by rw [hζω, mul_one]
        _ = ζ₀ ^ j * (ω ^ (m' * j) * ω ^ j) := by ring
        _ = ζ₀ ^ j := by rw [this, mul_one]
    rw [hlast]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc, ← map_mul]
    congr 2
    calc ω ^ (i * j) = ω ^ (i * j) * (ζ₀ ^ j * ω ^ j) := by rw [hζω, mul_one]
      _ = ζ₀ ^ j * ω ^ ((i + 1) * j) := by ring
  have hsum : ∑ j ∈ range (m' + 1), y j = ((m' + 1 : ℕ) : K) • x := by
    simp only [y]
    rw [sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    rw [sum_range_succ']
    have hz : ∀ i ∈ range m', algebraMap K E (∑ j ∈ range (m' + 1), ω ^ ((i + 1) * j)) *
        (σ ^ (i + 1)) x = 0 := by
      intro i hi
      have hωp : IsPrimitiveRoot ω (m' + 1) := hζ.inv
      have hne : ω ^ (i + 1) ≠ 1 :=
        hωp.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i) (by simp at hi; omega)
      have : ∑ j ∈ range (m' + 1), ω ^ ((i + 1) * j) = 0 := by
        simp_rw [pow_mul]
        rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hωm, one_pow, sub_self, zero_div]
      rw [this, map_zero, zero_mul]
    rw [sum_eq_zero hz, zero_add]
    simp [Algebra.smul_def]
  by_contra hn
  push Not at hn
  have hall : ∀ j ∈ range m', y (j + 1) = 0 := by
    intro j hj
    by_contra hy
    have hne : ζ₀ ^ (j + 1) ≠ 1 :=
      hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero j) (by simp at hj; omega)
    have hp1 : (ζ₀ ^ (j + 1)) ^ (m' + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    exact hn _ _ hy hne hp1 (heig (j + 1))
  rw [sum_range_succ', sum_eq_zero hall, zero_add] at hsum
  have h0 : σ (y 0) = y 0 := by rw [heig 0, pow_zero, map_one, one_mul]
  rw [hsum, map_smul] at h0
  exact hσx (smul_right_injective E hm h0)

end G
end PadicSections
