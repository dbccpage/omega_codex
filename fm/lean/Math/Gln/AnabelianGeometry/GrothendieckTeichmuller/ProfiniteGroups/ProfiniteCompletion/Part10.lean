import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Holomorphic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.HolomorphicCovering
noncomputable section
open Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem pathGroupTopologyFacts_of_rightExactCompletion (lex : P1.CompletionLeftExact) (auxiliaryDatum : P1.RightExactCompletion) : PathGroupTopologyFacts :=
  have ph := profinitePi_of_premises pathClassGroup_basics_holds lex
  have kc := kernelClosure_of_premises ph pathClassGroup_basics_holds auxiliaryDatum lex
  have ho := holonomy_of_cover holonomy_cover_holds
  have fe := fillExtension_of_premises ho (holonomy_implication_of_initial initial_lemma_holds)
  ⟨pathClassGroup_basics_holds, niceImplication_holds, ph, separation_holds, kc, pathGroupExt_holds, homotopy_statement_holds, convex_statement_holds, product_statement_of_premises homotopy_statement_holds pathClassGroup_basics_holds ph, initial_lemma_holds, holonomy_cover_holds, ho,
    holonomy_implication_of_initial initial_lemma_holds, holonomyNatural_holds, discreteCovering_of_pathClassGroup_basics pathClassGroup_basics_holds, coverQuotient_of_premises pathClassGroup_basics_holds (discreteCovering_of_pathClassGroup_basics pathClassGroup_basics_holds), coverExists_of_premises holonomy_cover_holds (holonomy_implication_of_initial initial_lemma_holds) ho,
    fe, fillingOnto_of_initial initial_lemma_holds, fillKernel_of_premises fe (fillingOnto_of_initial initial_lemma_holds) kc ph pathClassGroup_basics_holds, thin_holds, firstRingLemma_of_convex convex_statement_holds⟩

end PadicSections.GrothendieckTeichmullerTheory.T
