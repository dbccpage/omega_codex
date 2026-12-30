import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.DeterminantStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.DivisorsOfFunctions

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem exists_isUnif_of_frobeniusModel (q : ℕ) (hPD : PrincipalDivisorDegreeZero₅.{u} q) (k F : Type u) [Field k] [IsAlgClosed k]
    [CharP k q] [Field F] [Algebra k F] (hq : q.Prime) (hk : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x)
    (hF : IsFunField k F) (g : ℤ) (hg : IsGenus k F g) (hg2 : 2 ≤ g) (hgq : g < (q : ℤ))
    (m : FrobeniusModel q k F) (V : HPlace k F) : ∃ t : F, IsUnif V t := by
  classical
  by_contra h
  simp only [not_exists] at h
  have hP : IsDivOf k F (1 : F) (Finsupp.single V (1 : ℤ)) := by
    intro W t ht
    by_cases hW : W = V
    · subst hW; exact absurd ht (h t)
    · rw [Finsupp.single_apply, if_neg (Ne.symm hW)]; simp
  have h1 := hPD k F hq hk hF g hg hg2 hgq m 1 _ one_ne_zero hP
  simp [HDiv.deg, Finsupp.sum_single_index, PadicSections.V.CPDeg1_all k F hF V] at h1

theorem placeValueNeZeroOffDivisor_holds (q : ℕ) : PlaceValueNeZeroOffDivisor.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m _ hPD a B V ha hB hBV
  have hU := exists_isUnif_of_frobeniusModel q hPD k F hq hk hF g hg hg2 hgq m V
  exact placeValue_ne_zero_of_valuation_eq_one hF V (valuation_eq_one_of_isDivOf_eq_zero hU hB hBV)

end O
end PadicSections
