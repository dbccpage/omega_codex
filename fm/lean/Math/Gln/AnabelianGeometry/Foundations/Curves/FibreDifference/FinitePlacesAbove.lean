import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.FiniteFibers
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DefiningPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DefiningPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.FiniteNonunitPlaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem finite_places_above_embedding {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
    [IsAlgClosed k] (hK : IsFunField k K₁) (σ : F →ₐ[k] K₁) (V : HPlace k F) :
    {P : HPlace k K₁ | V.1 = VBs σ P}.Finite := by
  have hV : ∃ x : F, x ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun x _ => h x)
  obtain ⟨x, hx⟩ := hV
  refine (finite_places_not_valuation_le_one hK (σ x)).subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP ⊢
  intro hle
  apply hx
  rw [hP, VBs, ValuationSubring.mem_comap]
  exact (ValuationSubring.valuation_le_one_iff _ _).1 hle


theorem indexMeetsMovingPointsFinitely_holds : IndexMeetsMovingPointsFinitely := by
  classical
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad _ _ Zt
  have : IsAlgClosed k := hI.2.2.2.2.2.2.1.1
  let S : Finset (HPlace k F) := Zt.1.support ∪ Zt.2.1.support ∪ Zt.2.2.support
  have hfin : (⋃ V ∈ (S : Set (HPlace k F)),
      ({P : HPlace k K₁ | V.1 = VBs Y P} ∪ ⋃ j, {P : HPlace k K₁ | V.1 = VBs (z j) P})).Finite :=
    S.finite_toSet.biUnion fun V _ =>
      (finite_places_above_embedding hK Y V).union (Set.finite_iUnion fun j => finite_places_above_embedding hK (z j) V)
  refine hfin.subset ?_
  intro P hP
  simp only [SupportsOffSet, Set.mem_ofPred_eq, not_forall, not_not] at hP
  obtain ⟨V, hV, hVP⟩ := hP
  simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, exists_prop]
  refine ⟨V, ?_, ?_⟩
  · simp only [S, Finset.mem_union, Finsupp.mem_support_iff]
    rcases hV with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · simpa [PlacesBelowPoint] using hVP

end G
end PadicSections
