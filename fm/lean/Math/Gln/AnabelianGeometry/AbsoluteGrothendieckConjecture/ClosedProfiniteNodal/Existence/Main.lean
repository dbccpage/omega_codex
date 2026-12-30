import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ConverseIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Converse.Existence

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem one_le_nv_of_isStableConnectedShape {k n : ℕ} {S : NodalGraphShape k n} (hS : IsStableConnectedShape S) (v : Fin (S.r + 1)) : 1 ≤ S.nv v := by
  by_contra h0
  have hb : ∀ b : GraphFlag k n, S.vx b ≠ v := fun b hb => h0 ((S.ev v).symm ⟨b, hb⟩).pos
  by_cases h : v = 0
  · exact hb (Sum.inl (⟨0, hS.1⟩, true)) (hS.2.2 {v} h.symm (fun e => iff_of_false (hb _) (hb _)) _)
  · exact hS.2.2 {v}ᶜ (Ne.symm h) (fun e => iff_of_true (hb _) (hb _)) v rfl

theorem ex_main (hF : GraphFundamentalGroupExists₂) (hL : FundamentalGroupProfiniteUniversal) (hT : Type_Cut) (hI : VertexGroupsInject₂) (hG : ImageGraphOfGroupsStatement) (hA : AmalgamationOfVertexExtensions p)
    (hLo : Loc_Cut p) (hE : Edge_Cut p) (hRig : Rig_Cut p) (hFx : Fix_Cut p) (hSt : Stab_Cut p) (hRe : Re_Cut p) : NodalExtensionExistsOfDatum p := by
  intro hp Γ k S δ ε hΓ hS hδ hε
  choose B i1 i2 i3 i4 i5 i6 pr C y α β ψ hloc using fun v : Fin (S.r + 1) =>
    hLo hp Γ (S.Fa v) (δ.X v) (S.gv v) (S.nv v) (S.ev v) (δ.h v) ε hΓ (hδ.1 v) (one_le_nv_of_isStableConnectedShape hS v) (hS.2.1 v) hε
  choose O1 O2 κ1 κ2 Q hQ using fun e : Fin k =>
    hE hp Γ ε (δ.θ e) (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.ft e) _
      (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.fo e) _ hε (hδ.2 e).2.2 (hloc _).1 (hloc _).1
      (NodalDataConverse.parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).1) (NodalDataConverse.parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).2.1)
  have hH0 := fun v => (hloc v).1.2
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hH0 v).2.1
  have hV : ProfiniteVertexGroupsMarked y α β := fun v => (hH0 v).2.2.2.2.2.1
  obtain ⟨F, _, _, _, _, _, _, i0, t0, hU0⟩ := hF k 0 S (fun v => (pr v).ker) y rfl hS
  obtain ⟨E, _, _, _, _, _, _, π, i, t, J, hGl⟩ := hA hL Γ k 0 S B pr y Q F i0 t0 hΓ
    (fun v => ⟨(hH0 v).2.1, (hH0 v).2.2.1⟩) (fun e => (hQ e).2.2.2.2.1) hU0
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hGl.1
  have hi := hI k 0 S (fun v => (pr v).ker) y α β π.ker i t rfl hS hV hGl.2.2.1
  obtain ⟨g, α', β', x, hM, hg, hcnt, hx⟩ := hT k 0 S (fun v => (pr v).ker) y α β π.ker i t rfl hS hV hGl.2.2.1
  obtain rfl : x = NodalSurfaceGroup.nl π.ker := funext fun j => j.elim0
  obtain ⟨h0, hN, h1, h2⟩ := hFx hRig hG hp Γ k 0 S B pr y Q E π i t J α β g α' β' _ ε δ.h C rfl hS hε
    (fun v => (hloc v).1) hGl hi hM hg hcnt hx
  obtain ⟨C', hC'⟩ := hRe hSt hp Γ k 0 S B pr y Q E π i t J α β g α' β' _ δ ε C ψ hε hloc
    (fun e => ⟨(hQ e).2.2.2.2.1, O1 e, O2 e, κ1 e, κ2 e, (hQ e).1, (hQ e).2.1, (hQ e).2.2.1, (hQ e).2.2.2.1,
      (hQ e).2.2.2.2.2⟩) hGl hi h0 hN h2
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π, g, α', β',
    _, C', ⟨h0.1, h0.2.1, h0.2.2.1, hg, hM⟩, ⟨hS.1, hN.1, hN.2.1, hN.2.2.1.1, hN.2.2.2⟩, h1, hC'⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
