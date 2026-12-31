import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.BrauerNesbitt

namespace UnitarySimilitudeShimura

theorem crystallineSemisimplificationTwist_holds : CrystallineSemisimplificationTwist := fun _ _ _ _ _ _ _ _ hr hr' hc =>
  ⟨fun hs ht => Cr.partI hr hr' hc hs ht, fun χ m hm h hu => Cr.partII hr' hc χ m hm h hu⟩

end UnitarySimilitudeShimura
