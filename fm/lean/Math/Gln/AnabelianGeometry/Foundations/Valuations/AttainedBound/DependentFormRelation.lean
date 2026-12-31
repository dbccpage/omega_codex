import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineADropRel_homog {k : Type} [Field k] {r s e : ℕ} (Q : Fin s → MvPolynomial (Fin r) k) (he : 1 ≤ e)
    (hQ : ∀ j, (Q j).IsHomogeneous e) (hnd : ¬ AlgebraicIndependent k Q) :
    ∃ d, ∃ P : MvPolynomial (Fin s) k, P ≠ 0 ∧ P.IsHomogeneous d ∧ aeval Q P = 0 := by
  rw [algebraicIndependent_iff] at hnd
  simp only [not_forall] at hnd
  obtain ⟨P, hP0, hP⟩ := hnd
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d P ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    apply hP
    rw [← sum_homogeneousComponent (φ := P)]
    exact Finset.sum_eq_zero (fun i _ => hc i)
  refine ⟨d, _, hd, homogeneousComponent_isHomogeneous d P, ?_⟩
  have key : homogeneousComponent (e * d) (aeval Q P) = aeval Q (homogeneousComponent d P) := by
    conv_lhs => rw [← sum_homogeneousComponent (φ := P)]
    rw [map_sum, map_sum]
    rw [Finset.sum_eq_single d]
    · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous d P).aeval Q hQ), if_pos rfl]
    · intro b _ hb
      rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous b P).aeval Q hQ), if_neg]
      intro h
      exact hb (Nat.eq_of_mul_eq_mul_left (by omega) h).symm
    · intro hd'
      rw [Finset.mem_range, not_lt] at hd'
      exact absurd (homogeneousComponent_eq_zero d P (by omega)) hd
  rw [← key, hP0, map_zero]

theorem GrdNineADropRel_prim {k : Type} [Field k] (O : ValuationSubring k) {s : ℕ} (P : MvPolynomial (Fin s) k) (hP : P ≠ 0) :
    ∃ a : k, a ≠ 0 ∧ ∃ P₀ : MvPolynomial (Fin s) O, map O.subtype P₀ = C a * P ∧
      map (IsLocalRing.residue O) P₀ ≠ 0 := by
  obtain ⟨m₀, hm₀, hmax⟩ := P.support.exists_max_image (fun m => O.valuation (coeff m P))
    (support_nonempty.mpr hP)
  have hc0 : coeff m₀ P ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm₀
  refine ⟨(coeff m₀ P)⁻¹, inv_ne_zero hc0, ?_⟩
  have hmem : C (coeff m₀ P)⁻¹ * P ∈ Set.range (map O.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.mp hx
    have hm' : m ∈ P.support := by
      rw [CompatibilityTheory.MvPolynomial.mem_support_iff] at hm ⊢
      rw [CompatibilityTheory.MvPolynomial.coeff_C_mul] at hm
      exact right_ne_zero_of_mul hm
    refine ⟨⟨coeff m (C (coeff m₀ P)⁻¹ * P), ?_⟩, rfl⟩
    rw [← O.valuation_le_one_iff, CompatibilityTheory.MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    have h0 : O.valuation (coeff m₀ P) ≠ 0 := by simpa using hc0
    exact inv_mul_le_one_of_le₀ (hmax m hm') zero_le
  obtain ⟨P₀, hP₀⟩ := hmem
  refine ⟨P₀, hP₀, fun h => ?_⟩
  have h1 : coeff m₀ P₀ = 1 := by
    apply Subtype.val_injective
    have := congrArg (coeff m₀) hP₀
    rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0] at this
    simpa using this
  have := congrArg (coeff m₀) h
  rw [CompatibilityTheory.MvPolynomial.coeff_map, h1, map_one, CompatibilityTheory.MvPolynomial.coeff_zero] at this
  exact one_ne_zero this

end G
end PadicSections
