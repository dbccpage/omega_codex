import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.ExampleStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FiniteLevel.CentralSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FiniteLevel.UnipotentAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.OrderFiltration.UnipotentUnitMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.OrderFiltration.DeformedCoproduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.OrderFiltration.LeadingForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FreeAlgebra.IndependentLeadingForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.BracketNorms.SubspaceCoverings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.BracketNorms.IteratedBracketNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.BracketNorms.CentralSubgroupFromForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.ProLSurfaceGroup.Presentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.ProLSurfaceGroup.FullyInvariantSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.ProLSurfaceGroup.ProcyclicIntersection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.ProLSurfaceGroup.CommutatorNotProcyclic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.ProPCompletion.Main

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem iteratedBracketNorms_holds : IteratedBracketNorms l := iteratedBracketNorms_of_prefixCutAlongLinearForm l (prefixCutAlongLinearForm_holds l)
theorem invariantCentralSubgroupOfLeadingForms_holds : AssemblyStatement l := invariantCentralSubgroupOfLeadingForms_of_bracketNorms l (nonProcyclicManyLeadingForms_holds l) (iteratedBracketNorms_holds l) (classDuality_holds l) characteristicSubgroupsCofinal_holds

theorem InstE_of (hO : InvariantCentralNonProcyclic l) : SurfaceGroupExample l := by
  intro g hg
  obtain ⟨G, i1, i2, i3, i4, i5, i6, a, b, hp, hs⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.co_exS l g hg
  have hn : ¬ IsProcyclicSubgroup (Der G) := existsCompleteCurveInstance_holds₇ l G ⟨g, a, b, hs⟩
  refine ⟨G, i1, i2, i3, i4, i5, i6, a, b, hp, hs, hn, fun U hU => ?_⟩
  refine hO G G MulAut.conj ⊤ Unit (fun _ => Der G) U hp ⟨g, a, b, hs⟩ inferInstance ?_ ?_ ?_
    (fun _ => ⟨Subgroup.isClosed_topologicalClosure _, hn⟩) hU
  · rw [Subgroup.index_top, Nat.dvd_one]
    exact (Fact.out : l.Prime).ne_one
  · intro π _ t _ x
    show t (π * x * π⁻¹) = t x
    rw [map_mul, map_mul, map_inv, mul_comm (t π), mul_inv_cancel_right]
  · intro π
    show Continuous fun x : G => π * x * π⁻¹
    fun_prop

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
