import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part06

namespace PadicSections.GrothendieckTeichmullerTheory.X.D

theorem polynomialFamily_d1 (l : BaseFacts) : D1 := polynomialFamily_h1 l.lim galoisActionLemma_holds moveExistenceAndForgetting_holds sw_holds₂

theorem polynomialFamily_d2 (l : BaseFacts) : D2 := polynomialFamily_h2 galoisActionLemma_holds moveExistenceAndForgetting_holds sm_holds₂ (polynomialFamily_d1 l)

theorem polynomialFamily_d3 (l : BaseFacts) (k : EquivariantTuples.EquivarianceFacts) : D3 :=
  polynomialFamily_h3 l.b l.p3 k l.pu l.lu ts_holds₂ fa_holds₂ polynomialFamily_l0 polynomialFamily_l1 galoisActionLemma_holds moveExistenceAndForgetting_holds familyOfForms_holds (polynomialFamily_d1 l)

theorem polynomialFamily_d4 (l : BaseFacts) (zr : ProfiniteEndomorphisms.RestrictionAlongFieldMap) : D4 := d4_of l.b zr polynomialFamily_h4 h5_holds

end PadicSections.GrothendieckTeichmullerTheory.X.D
