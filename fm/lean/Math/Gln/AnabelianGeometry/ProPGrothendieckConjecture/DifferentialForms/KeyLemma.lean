import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.SurfaceGroupTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TowerClasses.RamifiedTowerPoints

theorem ProPGrothendieck.key_main (p : ℕ) [Fact p.Prime] : ProPGrothendieck.KeyPointsOfMetabelianJets p := ProPGrothendieck.C.key_of p (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N.closedSurfaceTowers_Om1 p)
