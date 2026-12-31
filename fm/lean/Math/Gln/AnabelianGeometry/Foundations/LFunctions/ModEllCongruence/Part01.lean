import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open Polynomial KummerReductionSourceData

theorem teichmullerRingFiniteIntegral_holds : TeichmullerRingFiniteIntegral := by
  classical
  intro k _ p _ om Q hQ
  refine ⟨?_, ?_⟩
  · apply Set.Finite.image
    have hne : (X ^ Q - X : (AlgebraicClosure k)[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ (by omega)
    refine ((X ^ Q - X : (AlgebraicClosure k)[X]).roots.toFinset.finite_toSet).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [mem_roots hne]
    simp [IsRoot, hx]
  · rintro g ⟨x, -, rfl⟩
    by_cases hx : x = 0
    · rw [hx, om.zero]; exact isIntegral_zero
    · obtain ⟨n, hn, h1⟩ := om.root x hx
      have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hpn : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) _)
      have hpos : 0 < p ^ n - 1 := by omega
      have hi : IsIntegral ℤ (om.om x ^ (p ^ n - 1)) := by rw [h1]; exact isIntegral_one
      exact IsIntegral.of_pow hpos hi

end SUnitExceptionalSet
end G
end PadicSections
