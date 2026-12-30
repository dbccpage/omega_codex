import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootHomomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.BracketOfLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Unipotence.Lemmas

namespace ProPGrothendieck.SO.A.U
theorem rw_of (rh : RootsAreHomomorphisms) : RootWeightsAmongGenerators := fun p _ Y G s q U mo ju sm ss hq nm fl cr => W.rw_c G s U mo.1 (bracketOfLogarithms_of_Ju ju fun k m => (sm k m).1) (fun k m => (sm k m).1) ss nm cr fun D a B b c d =>
  (rh p Y G s q U mo ju sm ss hq nm fl cr D a B b c d).imp fun _ => .imp fun _ => .imp fun _ => .imp_right fun h k => ⟨(h k).1, (h k).2.1, (h k).2.2.2⟩
end ProPGrothendieck.SO.A.U
