import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.PositiveFixed
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.FixedPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.FixedPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Cocycle
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part08

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas
theorem all_of (h : P1.All) : All :=
  have hr := RF_holds
  have hf := free_universal_of_residuallyFinite h hr
  have ha := free_abelianization_of h hf
  have h0 := multiTwistFixedPointsDisc_of_fixedDiscreteCore h hf fxd
  have hx := basisElementCentraliserFacts_of_freeness h hf ha h0
  have hc := cocycleExistence_of_all h hf
  have hq := q1_of h hf hc
  ⟨hf, ha, h0, multiTwistFixedPointsSphere_of_disc h hf h0, hx, hc, hq, q2_of h hf hc hq, pairDeterminedByOuterClass_of_abelianisation h hf ha hx⟩
theorem uf1 : OuterClassStatement := outerClassStatement_holds
end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
