import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem exists_normalized_poly_coeff_mem {M : Type*} [Field M] (v : ValuationSubring M) (K0 : Subfield M)
    (f : Polynomial M) (hf0 : f ≠ 0) (hfK : ∀ i, f.coeff i ∈ K0) :
    ∃ g : Polynomial M, g.natDegree ≤ f.natDegree ∧ (∀ i, g.coeff i ∈ K0) ∧ (∀ i, g.coeff i ∈ v) ∧
      (∃ k, k ≤ f.natDegree ∧ g.coeff k = 1) ∧ ∀ u, f.eval u = 0 → g.eval u = 0 := by
  obtain ⟨k, hk, hkmax⟩ := f.support.exists_max_image (fun i => v.valuation (f.coeff i))
    (Polynomial.support_nonempty.mpr hf0)
  have hck : f.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  refine ⟨Polynomial.C (f.coeff k)⁻¹ * f, (Polynomial.natDegree_C_mul_le _ _), ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_C_mul]
    exact K0.mul_mem (K0.inv_mem (hfK k)) (hfK i)
  · intro i
    rw [Polynomial.coeff_C_mul, ← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
    have hpos : v.valuation (f.coeff k) ≠ 0 := by simpa using hck
    by_cases hi : i ∈ f.support
    · have h1 := hkmax i hi
      calc (v.valuation (f.coeff k))⁻¹ * v.valuation (f.coeff i)
          ≤ (v.valuation (f.coeff k))⁻¹ * v.valuation (f.coeff k) := by gcongr
        _ = 1 := inv_mul_cancel₀ hpos
    · rw [Polynomial.notMem_support_iff.mp hi]; simp
  · exact ⟨k, Polynomial.le_natDegree_of_mem_supp k hk, by
      rw [Polynomial.coeff_C_mul]; exact inv_mul_cancel₀ hck⟩
  · intro u hu
    simp [Polynomial.eval_mul, hu]

end KummerReductionSourceData
end G
end PadicSections
