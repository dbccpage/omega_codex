import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Part04
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Part06

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness

theorem markingUnique_M1 : M1 := mk_l1 GaloisActionOnCovers.TRN_holds
theorem markingUnique_l1 : l1 := mk_l1
theorem ringMapsConjugate_holds : RingMapsConjugate := ringMapsConjugate_of_valuationTransitivity GaloisActionOnCovers.fixedFieldValuationFact3_holds GaloisActionOnCovers.fixedElementQuotientFact1_holds GaloisActionOnCovers.fixedElementQuotientFact2_holds GaloisActionOnCovers.transitivityLemmaFirst_holds GaloisActionOnCovers.b2_tensorTransferUnipotentType
theorem markingUnique_lT : lT := lT_of_ringMapsConjugate ringMapsConjugate_holds
theorem markingUnique_M2 : M2 := mk_l2 GaloisActionOnCovers.fixedFieldValuation_holds GaloisActionOnCovers.TRN_holds GaloisActionOnCovers.VAL_holds ringMapsConjugate_holds
theorem markingUnique_l2 : l2 := mk_l2
theorem markingUnique_M3 : M3 := mk_l3 GaloisActionOnCovers.fixedFieldValuation_holds
theorem markingUnique_l3 : l3 := mk_l3
theorem markingUnique_M4 : M4 := mk_m4
theorem markingUnique_l5 : l5 := mk_l5
theorem markingUnique_M5 (c : ProfiniteBraidAction.Cen) : M5 := mk_l5 c mk_m4
theorem markingUnique_M6 : M6 := mk_m6
theorem markingsDifferByInner_of_cen (c : ProfiniteBraidAction.Cen) : MarkingsDifferByInner := mk_of markingUnique_M1 markingUnique_M2 markingUnique_M3 (markingUnique_M5 c)
theorem main_marked_of_centralizer (c : ProfiniteBraidAction.Cen) (h : Main) : Main' := main'_of (markingsDifferByInner_of_cen c) mk_m6 h

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
