import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Main
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Main02
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem exists_isGenus_of_isOddCharFunctionField (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F]
    (hS : IsOddCharFunctionField p k F) : ∃ g : ℤ, IsGenus k F g := by
  obtain ⟨hk, -, -, -, hF⟩ := hS
  have := hk
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k F hF
  exact ⟨_, hg⟩

theorem deg_principal_eq_zero_of_isOddCharFunctionField (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F]
    (hS : IsOddCharFunctionField p k F) : ∀ Y ∈ Prin k F, Y.deg = 0 := by
  obtain ⟨hk, -, -, -, hF⟩ := hS
  have := hk
  intro Y hY
  exact PadicSections.K.deg_principal_eq_zero k F hF Y hY

theorem no_good_pair_criterion_of_moving (hM : ∀ p l n : ℕ, GoodPairMoving p l n) : NoGoodPairCriterion :=
  no_good_pair_criterion_of_single_field (fun p l n => (exact_form_all_properties_holds p l n).2.2.2.1) divisorMovingLemma_holds exists_isGenus_of_isOddCharFunctionField deg_principal_eq_zero_of_isOddCharFunctionField hM

theorem bihomogeneous_criterion_of_moving (hM : ∀ p l n : ℕ, GoodPairMoving p l n) : BihomogeneousCriterion :=
  bihomogeneousCriterion_of_noGoodPairCriterion (no_good_pair_criterion_of_moving hM) fun p k F _ _ _ _ _ hp _ hF => j0Full p inferInstance inferInstance hp hF

end G
end PadicSections
