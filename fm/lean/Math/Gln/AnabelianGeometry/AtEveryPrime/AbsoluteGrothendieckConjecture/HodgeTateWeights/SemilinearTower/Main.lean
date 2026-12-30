import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussPoints

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R
variable (p : ℕ) [Fact p.Prime]

theorem r_Gal_atEveryPrime : GaloisTheoryStatementAtEveryPrime p := TowerGaloisTheory.gal_main_atEveryPrime (p := p)

theorem r_Pnt_atEveryPrime : Pnt_Cut_atEveryPrime p := TowerGaloisTheory.gauss_points_of_existence_atEveryPrime (p := p) (W71.w71_Ex_atEveryPrime p)

theorem homDifferentialFormExists_holds_atEveryPrime : HomDifferentialFormExistsAtEveryPrime p := LogarithmicForms.logarithmic_forms_of_homomorphisms_atEveryPrime (p := p) (W71.etaExistsUnique_holds₂ p) (W71.etaBoundByIndex_holds p) (r_Gal_atEveryPrime p) (r_Pnt_atEveryPrime p)

end AbsoluteGrothendieck.CurveHodgeTateWeights.R
