import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.GrothendieckTeichmuller.Combination
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part05

namespace PadicSections.GrothendieckTeichmullerTheory

theorem TowerInjectivity.inj_of (b : Base) (p : ModuliFrameLemmas.All) : TowerInjectivityStatement :=
  TowerInjectivity.all_of b (TowerInjectivity.freeGeneratorClaim_of_lemmas p) TowerInjectivity.gc_holds TowerInjectivity.cyclic_auxiliary_statement_holds TowerInjectivity.hs_holds (TowerInjectivity.co_of p) TowerInjectivity.i1_holds (TowerInjectivity.i2_of p) TowerInjectivity.i3_holds
    TowerInjectivity.hi_holds

end PadicSections.GrothendieckTeichmullerTheory
