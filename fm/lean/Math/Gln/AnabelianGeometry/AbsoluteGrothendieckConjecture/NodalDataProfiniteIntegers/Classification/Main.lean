import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.CurvesToData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.DataToCurves

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem unramifiedOfTrivialVertexKernels_of_nodalIsom (hS : Stab_Cut p) (hK : KummerCocycleProperties p) (hT : EdgeThicknessClass₂ p) (h6 : NodalIsomTheoremFixedGraph p) : LevelExtensionStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x E' _ _ _ _ _ _ π' g' α' β' x' k k' S S' A A' ε C C' δ δ' hH hH' hG hN hG' hN'
    h1 h1' hε hδ hδ' hR hR'
  have H := h6 hp Γ E π g n α β x E' π' g' α' β' x' k k' _ _ ε C C' _ _ hH hH' hG hN hG' hN' hε hR.1 hR'.1 h1 h1'
  exact ⟨fun a => a.elim fun Θ hΘ => (H.1 Θ hΘ).exists.elim fun D hD =>
      datum_iso_of_curves_iso hK hS hT hp hε hH hG h1 hδ hR hH' hG' h1' hδ' hR' D hD.1,
    fun a => (exists_curves_iso_of_datum_iso hK hS hT hp hε hH hG h1 hδ hR hH' hG' h1' hδ' hR' a).elim fun D hD =>
      (H.2 D hD).imp fun Θ hΘ => hΘ.1⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
