import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.Reductions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.TruncatedExpansions.Main

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem truncatedExpansionsOfPresentation_holds : TruncatedExpansionsOfPresentation l :=
  TauH_of l (twistSubOneRaisesOrder_holds l) (groupLikeDeformedCoproduct_holds l) (filteredAlgebraMapExists_holds l) (filteredAlgebraMapsAgree_holds l) (pGroupEmbedsUnipotentUnits_holds l)
theorem magnus_surfaceGroupLeadingForms_holds : SurfaceGroupMagnusLeadingForms l := Mag_of l (surfaceGroupHnnPresentation_holds l) (truncatedExpansionsOfPresentation_holds l) (noNegativeWeightOfEigenbases_holds₂ l)
theorem invariantCentralInCommutator_holds : InvariantCentralInCommutator l := invariantCentralInCommutator_of_leadingForms l (surfaceGroupHnnPresentation_holds l) (magnus_surfaceGroupLeadingForms_holds l) (invariantCentralSubgroupOfLeadingForms_holds l) (existsCompleteCurveInstance_holds₇ l)
theorem openSubgroupFormulation_holds₂ : FormStatement l := openSubgroupFormulation_of_leadingForms l (surfaceGroupHnnPresentation_holds l) (magnus_surfaceGroupLeadingForms_holds l) (invariantCentralSubgroupOfLeadingForms_holds l) (existsCompleteCurveInstance_holds₇ l)
theorem invariantCentralNonProcyclic_holds : InvariantCentralNonProcyclic l :=
  FormO_of l (surfaceGroupHnnPresentation_holds l) (magnus_surfaceGroupLeadingForms_holds l) (invariantCentralSubgroupOfLeadingForms_holds l) (existsCompleteCurveInstance_holds₇ l) (nonProcyclicMeetsCommutator_holds l)
theorem existsCurveGroupExtension_holds₂ : SurfaceGroupExample l := InstE_of l (invariantCentralNonProcyclic_holds l)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
