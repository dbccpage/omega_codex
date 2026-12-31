import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Classification.CurvesToData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Classification.DataToCurves

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem extensionIsoIffDataIso_of_closedNodalConverse (hS : Stab_Cut p) (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hT : EdgeThicknessClassStatement p) (h6 : ClosedNodalIsomorphismsFixedGraph p) (hB : ClosedNodalConverse p) :
    ExtensionIsoIffDataIso p := by
  intro hp Γ E _ _ _ _ _ _ π g α β E' _ _ _ _ _ _ π' g' α' β' k k' S S' A A' ε C C' δ δ' b b' c c' h1 h1' hε hδ hδ' hR hR'
  have H := h6 hp Γ E π g α β E' π' g' α' β' k k' _ _ ε C C' _ _ b b' c (hB hp Γ E π g α β k _ b c).2 c'
    (hB hp Γ E' π' g' α' β' k' _ b' c').2 hε hR.1 hR'.1 h1 h1'
  exact ⟨fun a => a.elim fun Θ hΘ => (H.1 Θ hΘ).exists.elim fun D hD => ⟨D.2,
      datum_iso_of_curves_iso₂ hK hS hT hp hε (NodalAlternative.isClosedSurfaceGroupExtension_of_hypB b) (NodalAlternative.nod_of_leglessNodalConclusion c) h1 (ok_scl hδ D.2) (edgeClasses_scl_of_real hR D.2) (NodalAlternative.isClosedSurfaceGroupExtension_of_hypB b') (NodalAlternative.nod_of_leglessNodalConclusion c')
        h1' hδ' hR' D.1 hD.1⟩,
    fun a => a.elim fun u a => (exists_curves_iso_of_datum_iso₂ hK hS hT hp hε (NodalAlternative.isClosedSurfaceGroupExtension_of_hypB b) (NodalAlternative.nod_of_leglessNodalConclusion c) h1 (ok_scl hδ u) hR.1 (edgeClasses_scl_of_real hR u)
      (NodalAlternative.isClosedSurfaceGroupExtension_of_hypB b') (NodalAlternative.nod_of_leglessNodalConclusion c') h1' hδ' hR' a).elim fun D hD => (H.2 D u hD).imp fun Θ hΘ => hΘ.1⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
