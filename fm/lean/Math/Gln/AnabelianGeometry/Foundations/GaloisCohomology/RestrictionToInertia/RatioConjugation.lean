import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.KummerRatio

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

section Bas2

variable {p : ℕ} [Fact p.Prime] {K Om : Type} [Field K] [Field Om] [Algebra K Om]

theorem resBas2_normal {Q : ℕ} (hQ : ∃ m, 1 ≤ m ∧ Q = p ^ m) {y : Om} {b : K} (hy0 : y ≠ 0)
    (hy : y ^ (Q - 1) = algebraMap K Om b) (g h : Om ≃ₐ[K] Om) (hh : FixesRootAndConstants p y h) :
    FixesRootAndConstants p y (g * h * g⁻¹) := by
  refine ⟨?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := resBas_ratio (K := K) hy0 hy g⁻¹
    have hc : g⁻¹ y / y ∈ kO Om p := mem_kO_of_pow_sub_one_eq_one hQ h1
    simp only [AlgEquiv.mul_apply]
    rw [h2, map_mul, hh.2 _ hc, hh.1, ← h2, resBas_mul_inv]
  · simp only [AlgEquiv.mul_apply]
    rw [hh.2 _ (algEquiv_map_mem_kO g⁻¹ hx), resBas_mul_inv]

theorem resBas2_normal_iff {Q : ℕ} (hQ : ∃ m, 1 ≤ m ∧ Q = p ^ m) {y : Om} {b : K} (hy0 : y ≠ 0)
    (hy : y ^ (Q - 1) = algebraMap K Om b) (g h : Om ≃ₐ[K] Om) :
    FixesRootAndConstants p y (g * h * g⁻¹) ↔ FixesRootAndConstants p y h := by
  refine ⟨fun hh => ?_, resBas2_normal hQ hy0 hy g h⟩
  have := resBas2_normal hQ hy0 hy g⁻¹ _ hh
  simpa [mul_assoc] using this

theorem resBas2_ratio_conj {Q : ℕ} (hQ : ∃ m, 1 ≤ m ∧ Q = p ^ m) {y : Om} {b : K} (hy0 : y ≠ 0)
    (hy : y ^ (Q - 1) = algebraMap K Om b) (t g : Om ≃ₐ[K] Om)
    (ht : ∀ c : Om, c ^ (Q - 1) = 1 → t c = c) (hg : ∀ x ∈ kO Om p, g x = x) :
    (t * g * t⁻¹) y / y = g y / y := by
  obtain ⟨e1, e2⟩ := resBas_ratio (K := K) hy0 hy t⁻¹
  obtain ⟨c1, c2⟩ := resBas_ratio (K := K) hy0 hy g
  have he : t⁻¹ y / y ∈ kO Om p := mem_kO_of_pow_sub_one_eq_one hQ e1
  have hty : t (t⁻¹ y / y) * t y = y := by
    rw [← map_mul, ← e2, resBas_mul_inv]
  have key : t (g (t⁻¹ y)) = (g y / y) * y := by
    set e := t⁻¹ y / y
    set c := g y / y
    calc t (g (t⁻¹ y)) = t (e * (c * y)) := by rw [e2, map_mul, hg _ he, ← c2]
      _ = t e * t y * t c := by rw [map_mul, map_mul]; ring
      _ = c * y := by rw [hty, ht _ c1]; ring
  simp only [AlgEquiv.mul_apply]
  rw [key, mul_div_assoc, div_self hy0, mul_one]

end Bas2

end LFunctionModPrime
end G
end PadicSections
