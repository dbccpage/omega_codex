import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.LimitGraphOfGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.LimitFields

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem lm_lim (p : ℕ) [Fact p.Prime] (hC : ProfiniteSurfaceGroupLocal.TowerChainUnion p) : Lim_Cut p := by
  intro Γ E _ _ _ _ _ _ π k n S x L hπ h h3
  obtain ⟨D, y, t, hy, hl⟩ := lm_ex hπ (fun i => (h i).1) fun i => (h i).2.2
  choose K i1 i2 ac hK using lm_fld hC hπ (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2) h3 hy hl
    (noInclusions_of_chainLimit hπ (fun i => (h i).1) (fun i => (h i).2.2) h3 hl)
  exact ⟨@Lev.mk p _ Γ E _ π k n S ⊥ D y hy t K i1 i2 ac, rfl,
    isGraphOfGroups_of_chainLimit hπ (fun i => (h i).1) (fun i => (h i).2.2) h3 _ rfl hl, hK⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
