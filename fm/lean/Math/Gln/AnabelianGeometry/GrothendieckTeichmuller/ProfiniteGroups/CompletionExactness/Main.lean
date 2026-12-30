import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Extension
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Closure
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Quotient
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Groups
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Open
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.RightExact
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Injective
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Reduction
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Sequence
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.LeftExactPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.LeftExactPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.LeftExactPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.HopfPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.HopfPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.ProfiniteIntegers
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.IntegersPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.IntegersPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Universal

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem p1_lex : CompletionLeftExact := by
  have he := p1_ext; have hc := p1_cl; have ho := OPN_holds
  have hr := p1_red he hc ho (p1_inj he hc ho)
  intro K G _ _ f hf h
  apply hr K G f
  rcases h with h | h | ⟨hfg, hn, h | h⟩
  · exact inducesProfiniteTopology_of_finiteIndex K G f hf h
  · exact p1_lexRet K G f h
  · exact inducesProfiniteTopology_of_isComplement p1_seq K G f hf hfg hn h
  · exact inducesProfiniteTopology_of_center_eq_bot p1_seq he hc ho K G f hf hfg hn h

theorem p1_all : All where
  ext := p1_ext
  cl := p1_cl
  quo := p1_quo
  gr := p1_gr
  un := mapsDifferByCentraliser_holds
  opn := OPN_holds
  auxiliaryDatum := rightExactCompletion_of_extension_quotient p1_ext p1_cl p1_quo OPN_holds
  inj := p1_inj p1_ext p1_cl OPN_holds
  lex := p1_lex
  hopf := p1_hopf
  hopf' := hopfianInAmbient_of_hopfian p1_hopf p1_ext p1_cl
  zp := zp_laws_of_powersJointlyContinuous p1_ext powersJointlyContinuous_holds
  zh := profiniteIntegerProduct_holds
  uni := p1_uni (zp_laws_of_powersJointlyContinuous p1_ext powersJointlyContinuous_holds) profiniteIntegerProduct_holds

end P1
end PadicSections.GrothendieckTeichmullerTheory
