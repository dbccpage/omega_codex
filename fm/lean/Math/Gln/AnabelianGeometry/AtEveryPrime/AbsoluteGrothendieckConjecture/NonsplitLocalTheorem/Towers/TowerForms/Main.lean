import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.FixedCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.HomomorphismForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.StabiliserGenerator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.GaloisAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.BranchPointSum
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.Existence

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.CrossedProductExtension.W71
variable (p : ℕ) [Fact p.Prime]

theorem w76_Cus_atEveryPrime : Cus_Cut_atEveryPrime p := CP.open_subgroup_fixes_cusps₂_atEveryPrime p

theorem placeValuesAndClasses_holds₃_atEveryPrime : BasicStatementAtEveryPrime p := CP.bas_main_atEveryPrime p

theorem quotientByCuspInertia_holds₄_atEveryPrime : QuotientByCuspInertiaAtEveryPrime p := GM.cap_main_atEveryPrime (p := p) (w71_Ex_atEveryPrime p) (w76_Cus_atEveryPrime p)

theorem galoisTheoryStatement_holds₄_atEveryPrime : GaloisTheoryStatementAtEveryPrime p := GA.gal_main_atEveryPrime (p := p)

theorem points_exist_holds_atEveryPrime : Pnt_Cut_atEveryPrime p := GA.points_exist_of_existence_atEveryPrime (p := p) (w71_Ex_atEveryPrime p)

theorem homomorphismFormsExist_holds_atEveryPrime : HomomorphismFormsExist₂AtEveryPrime p := DE.homomorphismFormsExist_of_eta_of_galois₂_atEveryPrime (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (galoisTheoryStatement_holds₄_atEveryPrime p) (points_exist_holds_atEveryPrime p)

theorem differentialOfCharacter_holds₂_atEveryPrime : DifferentialOfCharacterAtEveryPrime p :=
  OM.differentialOfCharacter_of_homomorphismForms_atEveryPrime (p := p) (w71_Ex_atEveryPrime p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (galoisTheoryStatement_holds₄_atEveryPrime p) (points_exist_holds_atEveryPrime p) (homomorphismFormsExist_holds_atEveryPrime p)

theorem conjugationStatement_holds₃_atEveryPrime : ConjugationStatementAtEveryPrime p := OM.conj_main_atEveryPrime (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)

theorem gaussPointLambdaExists_holds₂_atEveryPrime : GaussPointLambdaExistsAtEveryPrime p := LA.lam_main_atEveryPrime p (galoisTheoryStatement_holds₄_atEveryPrime p) (homomorphismFormsExist_holds_atEveryPrime p) (w76_Cus_atEveryPrime p)

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

end
