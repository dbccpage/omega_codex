import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R
variable (p : ℕ) [Fact p.Prime]

theorem r_Gal : GaloisTheoryStatement p := TowerGaloisTheory.gal_main (p := p)
theorem r_Pnt : Pnt_Cut p := TowerGaloisTheory.gauss_points_of_existence (p := p) (W71.w71_Ex p)
theorem homDifferentialFormExists_holds : HomDifferentialFormExists p := LogarithmicForms.logarithmic_forms_of_homomorphisms (p := p) (W71.etaExistsUnique_holds₂ p) (W71.etaBoundByIndex_holds p) (r_Gal p) (r_Pnt p)

end AbsoluteGrothendieck.CurveHodgeTateWeights.R
