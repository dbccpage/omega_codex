import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CuspStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.HomomorphismFormsExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.StabiliserGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.GaloisAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.BranchPointSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.AlgebraicClosureForms

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers
open AbsoluteGrothendieck.WeakMarkings.U.W71
variable (p : ℕ) [Fact p.Prime]

theorem w76_Cus_atEveryPrime : Cus_Cut_atEveryPrime p := CP.open_subgroup_fixes_cusps_atEveryPrime p

theorem placeValuesAndClasses_holds₂_atEveryPrime : BasicStatementAtEveryPrime p := CP.bas_main_atEveryPrime p

theorem quotientByCuspInertia_holds₃_atEveryPrime : QuotientByCuspInertiaAtEveryPrime p := GM.cap_main_atEveryPrime (p := p) (w71_Ex_atEveryPrime p) (w76_Cus_atEveryPrime p)

theorem galoisTheoryStatement_holds₃_atEveryPrime : GaloisTheoryStatementAtEveryPrime p := GA.gal_main_atEveryPrime (p := p)

theorem w76_Pnt_atEveryPrime : Pnt_Cut_atEveryPrime p := GA.points_exist_of_gaussField_existence₂_atEveryPrime (p := p) (w71_Ex_atEveryPrime p)

theorem homomorphism_forms_exist_atEveryPrime : HomomorphismFormsExistAtEveryPrime p := DE.homomorphismFormsExist_of_eta_of_galois_atEveryPrime (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (galoisTheoryStatement_holds₃_atEveryPrime p) (w76_Pnt_atEveryPrime p)

theorem differentialOfCharacter_holds_atEveryPrime : DifferentialOfCharacterAtEveryPrime p :=
  OM.differentialOfCharacter_of_galoisTheory₂_atEveryPrime (p := p) (w71_Ex_atEveryPrime p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (galoisTheoryStatement_holds₃_atEveryPrime p) (w76_Pnt_atEveryPrime p) (homomorphism_forms_exist_atEveryPrime p)

theorem conjugationStatement_holds₂_atEveryPrime : ConjugationStatementAtEveryPrime p := OM.conj_main_atEveryPrime (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)

theorem gaussPointLambdaExists_holds_atEveryPrime : GaussPointLambdaExistsAtEveryPrime p := LA.lam_main_atEveryPrime p (galoisTheoryStatement_holds₃_atEveryPrime p) (homomorphism_forms_exist_atEveryPrime p) (w76_Cus_atEveryPrime p)

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers

end
