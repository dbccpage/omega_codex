import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.ImageGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexCurve.KernelTransport

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section

theorem imageGraphOfGroups_holds : ImageGraphOfGroups := by
  intro k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t x hS hV hU hi hx
  refine ⟨⟨fun v => ⟨?_, hS.2.1 v, ?_, congrArg Cyc (funext fun j => Subtype.ext ?_)⟩, hU.2.1, hx⟩, ?_⟩
  · exact (isCompact_range (hU.1 v)).isClosed
  · exact ProfiniteNodalTheorem.VertexCurve₂.preAll_map_symm (MonoidHom.ofInjective (hi v)).symm (NodalDataConverse.continuous_ofInjective_vertex_symm (hU.1 v) (hi v))
      (NodalDataConverse.continuous_ofInjective_vertex (hU.1 v) (hi v)) (hV v)
  · exact NodalDataConverse.imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v _
  · intro P _ _ φ s hφ hc
    obtain ⟨a, ⟨a1, a2, a3, a4⟩, hu⟩ := hU.2.2 P (fun v => (φ v).comp (i v).rangeRestrict) s
      (fun v => (hφ v).comp_continuous ((hU.1 v).subtype_mk _)) hc
    refine ⟨a, ⟨a1, a2, ?_, a4⟩, fun b hb => hu b ⟨hb.1, hb.2.1, fun v d => hb.2.2.1 v ⟨_, d, rfl⟩, hb.2.2.2⟩⟩
    rintro v ⟨_, d, rfl⟩
    exact a3 v d

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
