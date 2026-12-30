import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.FixedCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.HomomorphismForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ConjugationAndRatios
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ActionCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.TowerAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.StabiliserGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.CuspClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.CappedGroups.GaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.BranchPointSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.CoordinateChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ConjugateTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.Existence

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
open AbsoluteGrothendieck.CrossedProductExtension.W71
variable (p : ℕ) [Fact p.Prime]

theorem w76_Cus : Cus_Cut p := CP.open_subgroup_fixes_cusps₂ p
theorem placeValuesAndClasses_holds₃ : BasicStatement p := CP.bas_main p
theorem quotientByCuspInertia_holds₄ : QuotientByCuspInertia p := GM.cap_main (p := p) (w71_Ex p) (w76_Cus p)
theorem galoisTheoryStatement_holds₄ : GaloisTheoryStatement p := GA.gal_main (p := p)
theorem points_exist_holds : Pnt_Cut p := GA.points_exist_of_existence (p := p) (w71_Ex p)
theorem homomorphismFormsExist_holds : HomomorphismFormsExist₂ p := DE.homomorphismFormsExist_of_eta_of_galois₂ (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (galoisTheoryStatement_holds₄ p) (points_exist_holds p)
theorem differentialOfCharacter_holds₂ : DifferentialOfCharacter p :=
  OM.differentialOfCharacter_of_homomorphismForms (p := p) (w71_Ex p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (galoisTheoryStatement_holds₄ p) (points_exist_holds p) (homomorphismFormsExist_holds p)
theorem conjugationStatement_holds₃ : ConjugationStatement p := OM.conj_main (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)
theorem gaussPointLambdaExists_holds₂ : GaussPointLambdaExists p := LA.lam_main p (galoisTheoryStatement_holds₄ p) (homomorphismFormsExist_holds p) (w76_Cus p)

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
end
