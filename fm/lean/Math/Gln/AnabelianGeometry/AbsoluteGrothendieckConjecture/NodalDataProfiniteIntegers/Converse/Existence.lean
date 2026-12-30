import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_ex (hF : ProfiniteFundamentalGroupExists) (hL : FundamentalGroupProfiniteUniversal) (hT : Type_Cut) (hI : VertexGroupsInject) (hG : ImageGraphOfGroups) (hA : AmalgamationOfVertexExtensions p)
    (hLo : Loc_Cut p) (hE : Edge_Cut p) (hRig : Rig_Cut p) (hFx : Fix_Cut p) (hSt : Stab_Cut p) (hRe : Re_Cut p)
    (hB : SpecialCaseStatement p) : ProfiniteNodalDatumRealised p := by
  intro hp Γ k n S δ ε hΓ hS hδ hε
  choose B i1 i2 i3 i4 i5 i6 pr C y α β ψ hloc using fun v : Fin (S.r + 1) =>
    hLo hp Γ (S.Fa v) (δ.X v) (S.gv v) (S.nv v) (S.ev v) (δ.h v) ε hΓ (hδ.1 v) (NodalDataConverse.one_le_vertex_valence hS v) (hS.2.1 v) hε
  choose O1 O2 κ1 κ2 Q hQ using fun e : Fin k =>
    hE hp Γ ε (δ.θ e) (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.ft e) _
      (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.fo e) _ hε (hδ.2 e).2.2 (hloc _).1 (hloc _).1
      (NodalDataConverse.parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).1) (NodalDataConverse.parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).2.1)
  have hH0 := fun v => (hloc v).1.2
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hH0 v).2.1
  have hV : ProfiniteVertexGroupsMarked y α β := fun v => (hH0 v).2.2.2.2.2.1
  obtain ⟨F, _, _, _, _, _, _, i0, t0, hU0⟩ := hF k n S (fun v => (pr v).ker) y hS
  obtain ⟨E, _, _, _, _, _, _, π, i, t, J, hGl⟩ := hA hL Γ k n S B pr y Q F i0 t0 hΓ
    (fun v => ⟨(hH0 v).2.1, (hH0 v).2.2.1⟩) (fun e => (hQ e).2.2.2.2.1) hU0
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hGl.1
  have hi := hI k n S (fun v => (pr v).ker) y α β π.ker i t hS hV hGl.2.2.1
  obtain ⟨g, α', β', x, hM, hcnt, hx⟩ := hT k n S (fun v => (pr v).ker) y α β π.ker i t hS hV hGl.2.2.1
  obtain ⟨h0, hN, h1, h2⟩ := hFx hRig hG hp Γ k n S B pr y Q E π i t J α β g α' β' x ε δ.h C hS hε
    (fun v => (hloc v).1) hGl hi hM hcnt hx
  obtain ⟨hW, hC⟩ := hB hp Γ E π g n α' β' x k _ h0 hN
  obtain ⟨C', hC'⟩ := hRe hSt hp Γ k n S B pr y Q E π i t J α β g α' β' x δ ε C ψ hε hloc
    (fun e => ⟨(hQ e).2.2.2.2.1, O1 e, O2 e, κ1 e, κ2 e, (hQ e).1, (hQ e).2.1, (hQ e).2.2.1, (hQ e).2.2.2.1,
      (hQ e).2.2.2.2.2⟩) hGl hi h0 hN h2
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π, g, α', β', x,
    _, C', ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2, hW⟩, hN, hC, h1, hC'⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
