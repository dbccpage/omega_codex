import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.LinearFormNonzero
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
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.FiniteNonunitPlaces
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.PolynomialReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem reducesAt_mvPolynomial_X {k K₁ σ : Type} [Field k] [Field K₁] [Algebra k K₁] (P : HPlace k K₁) (i : σ) :
    E2RedAt P (MvPolynomial.X i : MvPolynomial σ K₁) (MvPolynomial.X i) := by
  have h := polynomial_reduction_map_algebraMap P (MvPolynomial.X i : MvPolynomial σ k)
  rwa [MvPolynomial.map_X] at h

theorem reducesAt_mvPolynomial_C {k K₁ σ : Type} [Field k] [Field K₁] [Algebra k K₁] {P : HPlace k K₁}
    {c : K₁} {a : k} (h : VValAt P c a) :
    E2RedAt P (MvPolynomial.C c : MvPolynomial σ K₁) (MvPolynomial.C a) := by
  classical
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_C, CompatibilityTheory.MvPolynomial.coeff_C]
  split_ifs
  · exact h
  · exact vValAt_zero P

theorem evalFormReducesNonzero_holds : EvalFormReducesNonzero := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad _ _
  obtain ⟨-, -, -, -, -, -, hF, -⟩ := hI
  have : IsAlgClosed k := hF.1
  refine ⟨?_, ?_⟩
  · unfold NetEvaluationForm
    exact ((MvPolynomial.isHomogeneous_X K₁ 0).add
      (MvPolynomial.isHomogeneous_C_mul_X (Y y) 1)).add (MvPolynomial.isHomogeneous_C_mul_X (Y g) 2)
  · refine ((finite_places_not_valuation_le_one hK (Y y)).union (finite_places_not_valuation_le_one hK (Y g))).subset ?_
    intro P hP
    by_contra hn
    rw [Set.mem_union, not_or] at hn
    obtain ⟨h1, h2⟩ := hn
    have h1' : P.1.valuation (Y y) ≤ 1 := by_contra fun h => h1 h
    have h2' : P.1.valuation (Y g) ≤ 1 := by_contra fun h => h2 h
    apply hP
    obtain ⟨a, ha⟩ := exists_vValAt_of_valuation_le_one hK P h1'
    obtain ⟨b, hb⟩ := exists_vValAt_of_valuation_le_one hK P h2'
    have hex : ∃ a b : k, VValAt P (Y y) a ∧ VValAt P (Y g) b := ⟨a, b, ha, hb⟩
    have hab := hex.choose_spec.choose_spec
    unfold EvaluationFormAtPlace NetEvaluationForm
    rw [dif_pos hex]
    refine ⟨?_, ?_⟩
    · exact polynomial_reduction_add (polynomial_reduction_add (reducesAt_mvPolynomial_X P 0)
        (polynomial_reduction_mul (reducesAt_mvPolynomial_C hab.1) (reducesAt_mvPolynomial_X P 1)))
        (polynomial_reduction_mul (reducesAt_mvPolynomial_C hab.2) (reducesAt_mvPolynomial_X P 2))
    · intro h0
      have h3 := congrArg (MvPolynomial.eval ![(1 : k), 0, 0]) h0
      simp at h3

end G
end PadicSections

end
