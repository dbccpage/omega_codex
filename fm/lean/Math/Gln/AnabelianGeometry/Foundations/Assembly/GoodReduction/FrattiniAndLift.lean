import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.PointPushingCount
import Gln.AnabelianGeometry.Foundations.Assembly.OuterActionFactoring.Part05
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.Main
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.ResidueFieldChoices
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.LiftedChoices
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.Main

namespace PadicSections
namespace G

theorem frattini_conj_lift_characters_of_genus_of_lift (hgen : GenusInvariantUnderConstantExtension) (hL : DivisibleDivisorFunctionLifting) (hPl : TowerPlaceReduction) :
    LiftConjPreservesCharOnJ :=
  frattini_liftConjPreservesCharOnJ_of_towerEmbeddingExists (towerEmbedding_of_reduction_inputs hgen F0_holds.1 F0_holds.2.1 (towerReduction_and_base_of_lifting hgen hL hPl).2)

theorem functionLifting_of_hasseJacobianNonvanishing (hJac : HasseJacobianNonvanishing) : DivisibleDivisorFunctionLifting :=
  lifting_of_choices_of_norm_of_jacobian F0_holds.2.1 residueField_lifting_choices lifts_of_residueField_choices exists_integral_norm_polynomial hJac

end G
end PadicSections
