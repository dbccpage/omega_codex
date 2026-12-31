import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BumpFunction
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Isomorphism
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Trivial
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Slice
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.ConnectedPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FibrePart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.FibrePart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FibrePart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.MarkingPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.ConnectedPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart13
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Covering
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.PositivePart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.PositivePart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.PositivePart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Rank
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Hurwitz
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.FibrePart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.FibrePart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart08

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem pathClassGroup_basics_of_all (p1 : P1.All) : UBas := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hUBas
theorem tzNiceOf (p1 : P1.All) : NiceOf := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hNiceOf
theorem profinitePi_of_all (p1 : P1.All) : PiHat := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hPiHat
theorem separation_of_all (p1 : P1.All) : Sep := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hSep
theorem kernelClosure_of_all (p1 : P1.All) : KerCl := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hKerCl
theorem pathGroupExt_of_all (p1 : P1.All) : PathFunctorExtendsToGroupHom := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hGExt
theorem homotopy_of_all (p1 : P1.All) : HomotopyStatement := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).homotopy_holds
theorem convex_of_all (p1 : P1.All) : Cvx := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).convex_holds
theorem product_of_all (p1 : P1.All) : ProductStatement := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).productStatement₂
theorem ini_of_p1All (p1 : P1.All) : Ini := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).ini_holds
theorem holonomyCover_of_all (p1 : P1.All) : HolCov := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hHolCov
theorem holonomy_of_all (p1 : P1.All) : Hol := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hHol
theorem tzHolOf (p1 : P1.All) : HolOf := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hHolOf
theorem holonomyNatural_of_all (p1 : P1.All) : HolNat := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hHolNat
theorem discreteCovering_of_all (p1 : P1.All) : UniquePathLifting := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hCovD
theorem coverQuotient_of_all (p1 : P1.All) : QuotientCoveringDeckCharacter := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hCovQ
theorem coverExists_of_all (p1 : P1.All) : CovEx := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hCovEx
theorem fillExtension_of_all (p1 : P1.All) : FillExt := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hFillExt
theorem tzFillOn (p1 : P1.All) : FillOn := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hFillOn
theorem fillKernel_of_all (p1 : P1.All) : FillKer := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hFillKer
theorem thin_of_all (p1 : P1.All) : Thin := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hThin
theorem firstRingLemma_of_all (p1 : P1.All) : AnnulusLoopsArePowersOfCircle := (pathGroupTopologyFacts_of_rightExactCompletion p1.lex p1.auxiliaryDatum).hRing1
theorem bump_of_all (p1 : P1.All) : Bump :=
  bump_function_holds 
theorem iso_of_p1All (p1 : P1.All) : Iso :=
  isotopy_of_bump (bump_of_all p1)
theorem trivialization_of_all (p1 : P1.All) : Triv :=
  local_trivialization_of_isotopy (iso_of_p1All p1)
theorem far_of_p1All (p1 : P1.All) : Far :=
  far_point_holds 
theorem slc_of_p1All (p1 : P1.All) : ConfigurationSlice :=
  slice_holds 
theorem covering_third_lemma_of_all (p1 : P1.All) : TcH :=
  covering_third_lemma_holds 
theorem connected_of_all (p1 : P1.All) : Cnn :=
  conf_connected_of (far_of_p1All p1) (covering_third_lemma_of_all p1) (slc_of_p1All p1) (thin_of_all p1)
theorem fibrationVariant_of_all (p1 : P1.All) : FibD :=
  fibration_discrete_of (trivialization_of_all p1) (far_of_p1All p1) (connected_of_all p1) (pathClassGroup_basics_of_all p1) (homotopy_of_all p1) (convex_of_all p1)
theorem discreteFibrationVariant_of_all (p1 : P1.All) : DiscreteFibrationVariant :=
  discreteFibrationVariant_of_fibration_discrete (fibrationVariant_of_all p1) (covering_third_lemma_of_all p1)
theorem moduliFibration_of_all (p1 : P1.All) : FibM :=
  fibration_moduli_of (fibrationVariant_of_all p1) (slc_of_p1All p1)
theorem turnLemma_of_all (p1 : P1.All) : ClusterTurnsExistAndConjugate :=
  turn_central_of (homotopy_of_all p1) (connected_of_all p1)
theorem moduli_quotient_ker_of_all (p1 : P1.All) : MkK :=
  moduli_quotient_ker_of (slc_of_p1All p1) (product_of_all p1) (firstRingLemma_of_all p1) (homotopy_of_all p1) (turnLemma_of_all p1) (convex_of_all p1) (pathClassGroup_basics_of_all p1) (profinitePi_of_all p1) (kernelClosure_of_all p1)
theorem tzFgOn (p1 : P1.All) : FgOn :=
  forget_onto_of (fibrationVariant_of_all p1) (covering_third_lemma_of_all p1) (moduli_quotient_ker_of_all p1)
theorem configurationFact_of_completionFacts (p1 : P1.All) : ConfigurationFact :=
  connected_of (connected_of_all p1)
theorem continuousNormalForm_of_completionFacts (p1 : P1.All) : ContinuousNormalForm :=
  normal_form_of_slice (slc_of_p1All p1)
theorem up_of_completionFacts (p1 : P1.All) : Up :=
  covering_fourth_lemma_of_premise (tzFgOn p1)
theorem simpleRootsCovering_of_completionFacts (p1 : P1.All) : SimpleRootsCovering :=
  covering_second_lemma_holds 
theorem covering_of_all (p1 : P1.All) : Cov :=
  covering_profinite_of (discreteCovering_of_all p1) (profinitePi_of_all p1) (pathClassGroup_basics_of_all p1) p1.inj p1.lex
theorem permutation_of_all (p1 : P1.All) : BraidPermutationStatement :=
  braid_permutation_holds 
theorem pos_of_p1All (p1 : P1.All) : Pos :=
  positive_braid_of_perm (permutation_of_all p1)
theorem positivity_first_lemma_of_all (p1 : P1.All) : PosU :=
  positive_braid_unique_of (pos_of_p1All p1) (permutation_of_all p1)
theorem strandErasure_of_all (p1 : P1.All) : ErasingStatement :=
  strand_erasure_of (positivity_first_lemma_of_all p1) (pos_of_p1All p1) (permutation_of_all p1)
theorem positivity_second_lemma_of_all (p1 : P1.All) : PosV :=
  positivity_of_permutation (pos_of_p1All p1) (permutation_of_all p1)
theorem full_twist_commute_of_all (p1 : P1.All) : OmC :=
  full_twist_commute_holds 
theorem rank_of_all (p1 : P1.All) : BraidGroupFact1 :=
  rank_order_holds 
theorem braidFirstLemma_of_all (p1 : P1.All) : BraidGroupFact2 :=
  braid_cocycle_of (pos_of_p1All p1) (permutation_of_all p1) (rank_of_all p1) (holonomy_of_all p1)
theorem braidSecondLemma_of_all (p1 : P1.All) : BrS :=
  braid_segment_of (braidFirstLemma_of_all p1) (pos_of_p1All p1) (permutation_of_all p1) (rank_of_all p1) (holonomy_of_all p1)
theorem braidThirdLemma_of_all (p1 : P1.All) : BraidGroupFact3 :=
  braid_discrete_of (braidFirstLemma_of_all p1) (braidSecondLemma_of_all p1) (positivity_first_lemma_of_all p1) (pos_of_p1All p1) (permutation_of_all p1) (rank_of_all p1) (convex_of_all p1) (ini_of_p1All p1) (holonomy_of_all p1) (pathClassGroup_basics_of_all p1)
theorem braidFifthLemma_of_all (p1 : P1.All) : BrF :=
  braid_forget_of (braidFirstLemma_of_all p1) (strandErasure_of_all p1) (rank_of_all p1) (pos_of_p1All p1) (permutation_of_all p1) (holonomy_of_all p1) (holonomyNatural_of_all p1)
theorem braidSixthLemma_of_all (p1 : P1.All) : BrT :=
  braidSixthLemma_of_premises (braidSecondLemma_of_all p1) (positivity_second_lemma_of_all p1) (braidFirstLemma_of_all p1) (holonomy_of_all p1) (rank_of_all p1) (pos_of_p1All p1) (permutation_of_all p1) (homotopy_of_all p1)
theorem freeness_third_lemma_of_all (p1 : P1.All) : FrC :=
  fibre_free_cocycle_holds 
theorem freeness_first_lemma_of_all (p1 : P1.All) : FrU :=
  freeness_first_lemma_of_premises (holonomyNatural_of_all p1) (freeness_third_lemma_of_all p1) (holonomy_of_all p1)
theorem freeness_fourth_lemma_of_all (p1 : P1.All) : FreenessFact1 :=
  fibre_free_forget_of (holonomyNatural_of_all p1) (freeness_third_lemma_of_all p1) (holonomy_of_all p1)
theorem freeness_fifth_lemma_of_all (p1 : P1.All) : FrB :=
  fibre_free_braid_of (holonomyNatural_of_all p1) (positivity_second_lemma_of_all p1) (freeness_third_lemma_of_all p1) (braidFirstLemma_of_all p1) (holonomy_of_all p1) (rank_of_all p1) (pos_of_p1All p1) (permutation_of_all p1)
theorem freeness_second_lemma_of_all (p1 : P1.All) : FrV :=
  freeness_second_lemma_of_first (freeness_first_lemma_of_all p1) (homotopy_of_all p1) (freeness_third_lemma_of_all p1) (holonomy_of_all p1)
theorem freeness_sixth_lemma_of_all (p1 : P1.All) : FreenessFact2 :=
  fibre_free_discrete_of (freeness_fifth_lemma_of_all p1) (freeness_second_lemma_of_all p1) (braidThirdLemma_of_all p1) (discreteFibrationVariant_of_all p1) (connected_of_all p1) (freeness_third_lemma_of_all p1) (holonomy_of_all p1) (rank_of_all p1) (pathClassGroup_basics_of_all p1)
theorem hurwitz_of_all (p1 : P1.All) : Hur :=
  hurwitz_move_holds 
theorem fibration_of_all (p1 : P1.All) : Fib :=
  fibration_profinite_of (fibrationVariant_of_all p1) (freeness_sixth_lemma_of_all p1) (kernelClosure_of_all p1) (profinitePi_of_all p1) (far_of_p1All p1) (pathClassGroup_basics_of_all p1) p1.lex p1.auxiliaryDatum
theorem completedFibration_of_all (p1 : P1.All) : FibC :=
  completedFibration_of_fibration (fibration_of_all p1) (covering_third_lemma_of_all p1)
theorem fibreSequence_of_completionFacts (p1 : P1.All) : FibreSequence :=
  fibration_exact_of (fibration_of_all p1) (slc_of_p1All p1) (covering_third_lemma_of_all p1) (moduliFibration_of_all p1)
theorem fp_of_completionFacts (p1 : P1.All) : FloorIsFibreProduct :=
  covering_first_lemma_of_fibration (fibration_of_all p1) (fibreSequence_of_completionFacts p1) (slc_of_p1All p1) (covering_third_lemma_of_all p1)
theorem freeness_seventh_lemma_of_all (p1 : P1.All) : FrP :=
  fibre_free_profinite_of (freeness_sixth_lemma_of_all p1) (kernelClosure_of_all p1) (profinitePi_of_all p1) (pathClassGroup_basics_of_all p1) p1.auxiliaryDatum p1.lex
theorem braidFourthLemma_of_all (p1 : P1.All) : BrP :=
  braid_profinite_of (braidThirdLemma_of_all p1) (kernelClosure_of_all p1) (profinitePi_of_all p1) (pathClassGroup_basics_of_all p1) p1.auxiliaryDatum p1.lex
theorem standard_braid_of_all (p1 : P1.All) : ModuliFrameLemmas.BraidRelationsLastPoint :=
  standard_braid_of (braidThirdLemma_of_all p1) (braidSixthLemma_of_all p1) (braidFifthLemma_of_all p1) (full_twist_commute_of_all p1) (freeness_fifth_lemma_of_all p1) (freeness_seventh_lemma_of_all p1) (fibreSequence_of_completionFacts p1) (turnLemma_of_all p1) (rank_of_all p1) (braidFirstLemma_of_all p1) (holonomy_of_all p1) (pos_of_p1All p1) (permutation_of_all p1) (pathClassGroup_basics_of_all p1) (profinitePi_of_all p1) (moduli_quotient_ker_of_all p1) (freeness_sixth_lemma_of_all p1)

theorem configurationFibrationFacts_of_all (p1 : P1.All) : ConfigurationFibrationFacts :=
  ⟨bump_of_all p1, iso_of_p1All p1, trivialization_of_all p1, far_of_p1All p1, connected_of_all p1, fibrationVariant_of_all p1, fibration_of_all p1, slc_of_p1All p1, covering_third_lemma_of_all p1, discreteFibrationVariant_of_all p1, completedFibration_of_all p1, moduliFibration_of_all p1, tzFgOn p1, moduli_quotient_ker_of_all p1, turnLemma_of_all p1⟩

theorem braidGroupFacts_of_all (p1 : P1.All) : BraidGroupFacts :=
  ⟨permutation_of_all p1, pos_of_p1All p1, positivity_first_lemma_of_all p1, strandErasure_of_all p1, positivity_second_lemma_of_all p1, full_twist_commute_of_all p1, rank_of_all p1, braidFirstLemma_of_all p1, braidSecondLemma_of_all p1, braidThirdLemma_of_all p1, braidFourthLemma_of_all p1, braidFifthLemma_of_all p1, braidSixthLemma_of_all p1, freeness_third_lemma_of_all p1, freeness_fifth_lemma_of_all p1, freeness_first_lemma_of_all p1, freeness_second_lemma_of_all p1, freeness_fourth_lemma_of_all p1, freeness_sixth_lemma_of_all p1, freeness_seventh_lemma_of_all p1, hurwitz_of_all p1⟩

end PadicSections.GrothendieckTeichmullerTheory.T
