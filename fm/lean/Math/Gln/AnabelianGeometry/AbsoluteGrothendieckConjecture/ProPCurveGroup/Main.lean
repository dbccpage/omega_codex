import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.BranchPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.GroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.LargeConstantField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.SemilinearAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.DivisorClasses.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.UnramifiedCoverValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.Free
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.CappingQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.CuspValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.SemilinearInertiaGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.SymplecticBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.ProPMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.CupProductNondegenerate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.InnerAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.Quotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.ZeroOrOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.Main

namespace AbsoluteGrothendieck.CurveSurfaceGroup

theorem w86_Big : Big_Cut := large_constant_extension_holds
theorem w86_Lay : Lay_Cut := layer_statement_holds
theorem w86_Inn : Inn_Cut := innerAutomorphisms_holds
theorem alternatingMatrixSymplecticBasis_holds : AlternatingMatrixSymplecticBasis := mk_symp

variable (p : ℕ) [Fact p.Prime]

theorem curveGroup_hypotheses_hold : In p := ⟨PuncturedLineInertia.riemannRochSpaceReduction_holds₂ p, PuncturedLineInertia.freeness_holds₅ p, PuncturedLineInertia.proPPadicPowers_holds₂ p, PuncturedLineInertia.HodgeTateDescent.puncturedLineGroup_langFixedVectorBasis⟩
theorem tateAlgebraLinearDivision_holds : DivisibilityStatement p := degree_zero_divisible_of_large_constants p w86_Big
theorem inertia_image_finite_pGroup_holds : Pow_Cut p := inertia_image_finite_pGroup p
theorem kummer_characters_holds₂ : Kch_Cut p := kummer_characters p
theorem curveGroupExists_holds : CurveGroupExists p := curveGroupExists_of_kummer p
theorem cuspCharacterValues_holds : CuspCharacterValues p := cuspCharacterValues_of_linearDivision p (tateAlgebraLinearDivision_holds p)
theorem curveGroup_freeness_holds : FreenessStatement p := fr_free p (curveGroup_hypotheses_hold p) (inertia_image_finite_pGroup_holds p) (kummer_characters_holds₂ p) (curveGroupExists_holds p) (tateAlgebraLinearDivision_holds p)
theorem capping_quotient_holds : Cap_Cut p := fr_cap p (inertia_image_finite_pGroup_holds p) (curveGroupExists_holds p)
theorem padic_cusp_character_values_holds : CuspValuesPadicIntStatement p := padic_cusp_character_values p
theorem surfaceGroup_marking_holds : Mk_Cut p := fr_mk p (inertia_image_finite_pGroup_holds p)
theorem w86_Sec : Sec_Cut p := semilinear_action_closure_holds p
theorem w86_Rho : Rho_Cut p := curve_group_action_holds
theorem cupProductNondegenerate_holds : CupProductNondegenerate p := wt_cup p
theorem markingTheorem_holds₄ : MarkingTheorem p := mk_mark p
theorem w86_Quo (hp : p ≠ 2) : Quo_Cut p := wt_quo p hp
theorem weightsZeroOrOne_holds : WeightsZeroOrOne p := weights_zero_or_one p
theorem w86_B : as_B p := ⟨curveGroupExists_holds p, inertia_image_finite_pGroup_holds p, cuspCharacterValues_holds p, curveGroup_freeness_holds p, cupProductNondegenerate_holds p, markingTheorem_holds₄ p, capping_quotient_holds p, padic_cusp_character_values_holds p,
  w86_Lay, w86_Sec p, w86_Rho p, surfaceGroup_marking_holds p, w86_Inn, w86_Quo p, weightsZeroOrOne_holds p⟩
theorem curveGroupTypeLe_holds : CurveGroupTypeLe p := curveGroupTypeLe_of_markingTheorem (curveGroupExists_holds p) (cuspCharacterValues_holds p) (curveGroup_freeness_holds p) (cupProductNondegenerate_holds p) (markingTheorem_holds₄ p)
theorem curveGroupWithCuspSection_holds : CurveGroupWithCuspSection p := as_curveEx (curveGroup_hypotheses_hold p) (w86_B p)
theorem rankFormula_of_coreStatement (h : CoreStatement₂ p) : RankFormula p := as_rank (w86_B p) h
theorem curveGroupMarkedType_of_coreStatement₂ (h : CoreStatement₂ p) : CurveGroupMarkedType p := curveGroupMarkedType_of_coreStatement (w86_B p) h
theorem homologyHodgeTateWeightsLeOne_of_coreStatement (h : CoreStatement₂ p) : HomologyHodgeTateWeightsLeOne p := as_le (w86_B p) h
theorem localTheoremConverse_of_coreStatement (h : CoreStatement₂ p) : CurveGroupLocalTheoremConverse p := as_conv (curveGroup_hypotheses_hold p) (w86_B p) h
theorem existsGraphMovingExtension_of_coreStatement (h : CoreStatement₂ p) : ExistsMarkedExtensionInstance p := as_inst (curveGroup_hypotheses_hold p) (w86_B p) h
theorem localTheoremIff_of_coreStatement (h : CoreStatement₂ p) (hL : W83.LocalTheoremOpenSubgroup p) : LocalTheoremIff p := as_iff (curveGroup_hypotheses_hold p) (w86_B p) h hL

end AbsoluteGrothendieck.CurveSurfaceGroup
