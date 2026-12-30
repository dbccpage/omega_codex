import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.StabiliserStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem one_le_vertex_valence {k n : ℕ} {S : NodalGraphShape k n} (h : S.IsStableConnectedWithLeg) (v : Fin (S.r + 1)) : 1 ≤ S.nv v := by
  by_contra hv
  have h0 : S.nv v = 0 := by omega
  have hb : ∀ b : GraphFlag k n, S.vx b ≠ v := fun b hb => by
    have := (S.ev v).symm ⟨b, hb⟩
    rw [h0] at this
    exact this.elim0
  by_cases h1 : v = 0
  · have := h.2.2 {w | w = v} h1.symm (fun e => iff_of_false (hb _) (hb _)) (S.vx (Sum.inr ⟨0, h.1⟩))
    exact hb _ this
  · exact h.2.2 {w | w ≠ v} (Ne.symm h1) (fun e => iff_of_true (hb _) (hb _)) v rfl

theorem as_grp (hFl : Flow_Cut) (hEx : GraphFundamentalGroupExists p) (hND : CupProductNondegenerateOnGraph p) (hT : Type_Cut p) (hI : Inj_Cut p)
    (hC : Cls_Cut p) (hG : ImageGraphProperty p) : GroupProperty p := by
  intro hp k n S D _ _ _ _ _ _ y α β hS hV
  refine ⟨hEx k n S D y hS, fun F _ _ _ _ _ _ i t hP hU => ?_⟩
  obtain ⟨g, α', β', x, hM, hcnt, hx⟩ := hT hFl hND k n S D y α β F i t hS hV hP hU
  have hfree : IsFreeProP p (⊤ : Subgroup F) := CurveSurfaceGroup.freeP_of_markSys hM
  have hi := hI hFl k n S D y α β F i t hS hV hP hU hfree
  obtain ⟨a1, a2, a3, a4⟩ := hG k n S D y α β F i t g x hS hV hP hU hi hx
  exact ⟨hi, g, α', β', x, hM, a1, hC hp F g n α' β' x k _ hP hM a1 a2 a3, a2, hcnt, a3, a4⟩

theorem parameter_symm_of_identifiesCurve {Γ : Subgroup (padicAbsGaloisGroup p)} {F E J : Type} [Group F] [Group E] {C : Cv p F E J} {X : MarkedFunctionFieldAction p Γ J}
    {pr : E →* Γ} {ψ : C.M ≃+* X.M} (h : IdentifiesCurve C X pr ψ) {c : J} {s : X.M} (hs : X.Par c s) : C.Par c (ψ.symm s) := by
  refine ⟨as_unif ψ.symm (fun z => ?_) hs.1, fun e => ψ.injective ?_⟩
  · rw [h.2.2, ψ.apply_symm_apply]
  · rw [h.2.1, ψ.apply_symm_apply, hs.2]

theorem as_ex (hG : GroupProperty p) (hL : Lim_Cut p) (hA : AmalgamationOfVertexExtensions p) (hH : HT_Cut p) (hW : GluedExtensionWeightCondition p) (hN : Nod_Cut p)
    (hR : ReMarking p) (hLo : Loc_Cut p) (hE : Edge_Cut p) (hF : Fix_Cut p) (hRe : Re_Cut p) : ProPNodalDatumRealised p := by
  intro hp Γ k n S δ ε hΓ hS hδ hε
  choose B i1 i2 i3 i4 i5 i6 pr C y α β ψ hloc using fun v : Fin (S.r + 1) =>
    hLo hR hp Γ (S.Fa v) (δ.X v) (S.gv v) (S.nv v) (S.ev v) (δ.h v) ε hΓ (hδ.1 v) (one_le_vertex_valence hS v) (hS.2.1 v) hε
  choose O1 O2 κ1 κ2 Q hQ using fun e : Fin k =>
    hE hp Γ ε (δ.θ e) (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.ft e) _
      (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.fo e) _ hε (hδ.2 e).2.2 (hloc _).1 (hloc _).1
      (parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).1) (parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).2.1)
  have hH0 := fun v => (hloc v).1.2.1
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hH0 v).2.1
  have hV : ProPVertexGroupsMarked p y α β := fun v => ⟨(hH0 v).2.2.2.1, (hH0 v).2.2.2.2.1⟩
  obtain ⟨⟨F, _, _, _, _, _, _, i0, t0, hP0, hU0⟩, hall⟩ := hG hp k n S (fun v => (pr v).ker) y α β hS hV
  obtain ⟨E, _, _, _, _, _, _, π, i, t, J, hGl⟩ := hA hL Γ k n S B pr y Q F i0 t0 hΓ
    (fun v => ⟨(hH0 v).2.1, (hH0 v).2.2.1⟩) (fun e => (hQ e).2.2.2.2.1) hP0 hU0
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hGl.1
  obtain ⟨hi, g, α', β', x, hM, hGood⟩ := hall π.ker i t hGl.2.2.1 hGl.2.2.2.1
  have hHyp := hW hH hL hp Γ k n S B pr y Q E π i t J α β g α' β' x hH0 (fun e => (hQ e).2.2.2.2.1) hGl hi hM
    hGood.2.2.2.2.2.2
  obtain ⟨h1, -, h2⟩ := hF hp Γ k n S B pr y Q E π i t J α β g α' β' x (fun v => (hloc v).1.2) hGl hi
  have hNo := hN hp Γ E π g n α' β' x k _ hHyp hGood h1 h2
  obtain ⟨C', hC'⟩ := hRe hF hp Γ k n S B pr y Q E π i t J α β g α' β' x δ ε C ψ hε hloc
    (fun e => ⟨(hQ e).2.2.2.2.1, O1 e, O2 e, κ1 e, κ2 e, (hQ e).1, (hQ e).2.1, (hQ e).2.2.1, (hQ e).2.2.2.1,
      (hQ e).2.2.2.2.2⟩) hGl hi hHyp hGood hNo
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π, g, α', β', x, _, C', hHyp, hGood, hNo, h1, hC'⟩

end
end AbsoluteGrothendieck.NodalDataConverse
