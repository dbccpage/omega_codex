import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.CoreOfDatum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.Main

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ IsContinuousIsoOver)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem nodalExtensionExistsOfDatum_of_hypotheses (hG : LeglessGraphFundamentalGroup p) (hL : NodalDataConverse.Lim_Cut p) (hA : AmalgamationOfVertexExtensions p) (hH : ClosedProPSurfaceNodal.HT_Cut p) (hW : ClosedProPSurfaceNodal.GluedExtensionWeights p)
    (hN : ClosedProPSurfaceNodal.Nod_Cut p) (hR : ReMarking p) (hLo : Loc_Cut p) (hE : Edge_Cut p) (hF : Fix_Cut p)
    (hRe : ClosedProPSurfaceNodal.Re_Cut p) : NodalExtensionExistsOfDatum p := by
  intro hp Γ k S δ ε hΓ hS hδ hε
  choose B i1 i2 i3 i4 i5 i6 pr C y α β ψ hloc using fun v : Fin (S.r + 1) =>
    hLo hR hp Γ (S.Fa v) (δ.X v) (S.gv v) (S.nv v) (S.ev v) (δ.h v) ε hΓ (hδ.1 v) (one_le_valence_of_stable_legless hS v) (hS.2.1 v) hε
  choose O1 O2 κ1 κ2 Q hQ using fun e : Fin k =>
    hE hp Γ ε (δ.θ e) (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.ft e) _
      (B _) _ (pr _) (C _) (y _) (δ.h _) _ _ (α _) (β _) (S.ev _) (S.fo e) _ hε (hδ.2 e).2.2 (hloc _).1 (hloc _).1
      (parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).1) (parameter_symm_of_identifiesCurve (hloc _).2 (hδ.2 e).2.1)
  have hH0 := fun v => (hloc v).1.2.1
  have : ∀ v, CompactSpace (pr v).ker := fun v => ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p (pr v) (hH0 v).2.1
  have hV : ProPVertexGroupsMarked p y α β := fun v => ⟨(hH0 v).2.2.2.1, (hH0 v).2.2.2.2.1⟩
  obtain ⟨⟨F, _, _, _, _, _, _, i0, t0, hP0, hU0⟩, hall⟩ := hG hp k S (fun v => (pr v).ker) y α β hS hV
  obtain ⟨E, _, _, _, _, _, _, π, i, t, J, hGl⟩ := hA hL Γ k 0 S B pr y Q F i0 t0 hΓ
    (fun v => ⟨(hH0 v).2.1, (hH0 v).2.2.1⟩) (fun e => (hQ e).2.2.2.2.1) hP0 hU0
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hGl.1
  obtain ⟨hi, g, a, b, hM, hGood⟩ := hall π.ker i t hGl.2.2.1 hGl.2.2.2.1
  have hHyp := hW hH hp Γ k S B pr y Q E π i t J α β g a b hH0 (fun e => (hQ e).2.2.2.2.1) hGl hi hM hGood
  obtain ⟨h1, -, h2⟩ := hF hp Γ k 0 S B pr y Q E π i t J α β g (fun _ => 1) (fun _ => 1) (nl _)
    (fun v => (hloc v).1.2) hGl hi
  have hNo := hN hp Γ E π g a b k _ hHyp hGood h1 h2
  obtain ⟨C', hC'⟩ := hRe hp Γ k S B pr y Q E π i t J α β g a b δ ε C ψ hε hloc
    (fun e => ⟨(hQ e).2.2.2.2.1, O1 e, O2 e, κ1 e, κ2 e, (hQ e).1, (hQ e).2.1, (hQ e).2.2.1, (hQ e).2.2.2.1,
      (hQ e).2.2.2.2.2⟩) hGl hi hHyp hGood hNo
  have hm := (hGood.2.1.1 ⟨0, hS.1⟩).1
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π, g, a, b, _, C',
    hHyp, ⟨_, hm, (hNo _ hm (NodalSurfaceGroup.not_mem_cusp_nl _)).2 ⟨_, 1, by rw [one_mul, inv_one, mul_one]⟩⟩, hGood, hNo, h1, hC'⟩

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
