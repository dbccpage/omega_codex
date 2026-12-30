import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.IntegralTruncation
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.PlaceTrace

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] (A : ValuationSubring K)
  [Algebra A L] [IsScalarTower A K L]

theorem mem_valuationSubring_of_isIntegral₉ (B' : ValuationSubring L) (hB' : ∀ a : A, algebraMap A L a ∈ B')
    {s : L} (hs : IsIntegral A s) : s ∈ B' := by
  obtain ⟨q, hq, hqs⟩ := hs
  let φ : A →+* B'.toSubring := (algebraMap A L).codRestrict B'.toSubring hB'
  have hI : IsIntegral B'.toLocalSubring.toSubring s := by
    refine ⟨q.map φ, hq.map φ, ?_⟩
    exact (Polynomial.eval₂_map (p := q) (f := φ) (g := algebraMap B'.toSubring L) (x := s)).trans
      hqs
  exact LocalSubring.mem_of_isMax_of_isIntegral B'.isMax_toLocalSubring hI

omit [IsScalarTower A K L] in
theorem valuation_lt_one_iff_algebraMap_lt_one (B : ValuationSubring L) (hB : B.comap (algebraMap K L) = A) (a : K) :
    A.valuation a < 1 ↔ B.valuation (algebraMap K L a) < 1 := by
  subst hB
  by_cases ha : a = 0
  · subst ha; simp
  · exact PadicSections.H.comap_algebraMap_valuation_lt_one_iff₂ B ha

omit [IsScalarTower A K L] in
theorem valuation_algebraMap_eq_one_of_comap (B : ValuationSubring L) (hB : B.comap (algebraMap K L) = A) (a : K)
    (ha : A.valuation a = 1) : B.valuation (algebraMap K L a) = 1 := by
  subst hB
  exact PadicSections.H.valuation_algebraMap_eq_one_of_comap₂ B ha

theorem exists_primitive_polynomial_aeval_eq_zero [FiniteDimensional K L] (x : L) :
    ∃ g : K[X], g ≠ 0 ∧ aeval x g = 0 ∧ (∀ i, A.valuation (g.coeff i) ≤ 1) ∧
      ∃ i, A.valuation (g.coeff i) = 1 := by
  set f := minpoly K x with hf
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hf0 : f ≠ 0 := minpoly.ne_zero hint
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.range (f.natDegree + 1))
    (fun i => A.valuation (f.coeff i)) ⟨f.natDegree, Finset.self_mem_range_succ _⟩
  have hc1 : A.valuation (f.coeff f.natDegree) ≤ A.valuation (f.coeff i0) :=
    hi0 _ (Finset.self_mem_range_succ _)
  have hlead : f.coeff f.natDegree = 1 := minpoly.monic hint
  rw [hlead, map_one] at hc1
  have hc0 : f.coeff i0 ≠ 0 := by
    intro h; rw [h, map_zero] at hc1; exact absurd hc1 (not_le.2 zero_lt_one)
  refine ⟨C (f.coeff i0)⁻¹ * f, mul_ne_zero (by simpa using hc0) hf0, ?_, ?_, i0, ?_⟩
  · rw [map_mul, minpoly.aeval, mul_zero]
  · intro i
    rw [coeff_C_mul, map_mul, map_inv₀]
    by_cases hi : i ≤ f.natDegree
    · have := hi0 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have hpos : 0 < A.valuation (f.coeff i0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc0)
      rw [inv_mul_le_iff₀ hpos, mul_one]; exact this
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero, mul_zero]; exact zero_le'
  · rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 hc0)]

end G
end PadicSections
