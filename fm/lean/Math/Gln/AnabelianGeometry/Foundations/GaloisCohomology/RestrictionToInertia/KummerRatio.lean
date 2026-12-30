import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

section Bas

variable {p : ℕ} {K Om : Type} [Field K] [Field Om] [Algebra K Om]

theorem resBas_mul_inv (g : Om ≃ₐ[K] Om) (x : Om) : g (g⁻¹ x) = x := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem resBas_inv_mul (g : Om ≃ₐ[K] Om) (x : Om) : g⁻¹ (g x) = x := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem algEquiv_map_mem_kO (g : Om ≃ₐ[K] Om) {x : Om} (hx : x ∈ kO Om p) : g x ∈ kO Om p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem mem_kO_of_pow_sub_one_eq_one [Fact p.Prime] {Q : ℕ} (hQ : ∃ m, 1 ≤ m ∧ Q = p ^ m) {c : Om} (hc : c ^ (Q - 1) = 1) :
    c ∈ kO Om p := by
  obtain ⟨m, hm, rfl⟩ := hQ
  refine ⟨m, hm, ?_⟩
  have h1 : 1 ≤ p ^ m := Nat.one_le_iff_ne_zero.2 (by
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  calc c ^ p ^ m = c ^ (p ^ m - 1) * c := by
        rw [← pow_succ]; congr 1; omega
    _ = c := by rw [hc, one_mul]

theorem resBas_y_ne {Q : ℕ} (hQ : 2 ≤ Q) {y : Om} {b : K} (hb : b ≠ 0)
    (hy : y ^ (Q - 1) = algebraMap K Om b) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow (by omega)] at hy
  exact hb ((map_eq_zero _).1 hy.symm)

theorem resBas_ratio {Q : ℕ} {y : Om} {b : K} (hy0 : y ≠ 0)
    (hy : y ^ (Q - 1) = algebraMap K Om b) (g : Om ≃ₐ[K] Om) :
    (g y / y) ^ (Q - 1) = 1 ∧ g y = (g y / y) * y := by
  refine ⟨?_, by field_simp⟩
  rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, ← hy, div_self (pow_ne_zero _ hy0)]

end Bas

end LFunctionModPrime
end G
end PadicSections
