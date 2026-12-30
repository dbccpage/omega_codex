import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Assembly.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.Statement

namespace AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
  AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem noStableClass_of_full_of_two_le_atEveryPrime (h : ProPCurveIsomorphisms.InAtEveryPrime p) (hN : MarkedGraphOfGroups.NodalStatementAtEveryPrime p) (hE : Emb_Cut_atEveryPrime p) (hF : Fin_Cut_atEveryPrime p) (hV : Vtx_Cut_atEveryPrime p)
    (hS : NoStableClassFormsEquivalent p) (hH : Hyp_Cut p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n) (T : PreAtEveryPrime A) (hn : 2 ≤ X.n)
    (hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (hT : T.Full) : NoStableNoncuspidalProcyclic p A.ρ1 X.x := by
  by_contra hns
  obtain ⟨_, _, _, _, hs, hy⟩ := hH A.G1 X.H0 X.F A.ρ1 X.ρ X.g X.n X.α X.β X.x X.hyp.1.2.2.1 X.hyp.2.1
    ⟨A.G1_open, A.cont, A.mem, A.res, A.marked⟩ A.ht X.w01
  obtain ⟨ε, hε⟩ := (h.grp (Qb p) (RatFunc (Qb p)) (AlgebraicClosure (RatFunc (Qb p))) ∅).1
  obtain ⟨k, G, a1, -, -, a2, -, a3, ⟨C, u, a4⟩, -, a5⟩ :=
    hN X.hyp.1.1 A.G1 (galoisSemidirect A.ρ1) (galoisSemidirectRight A.ρ1) X.g X.n _ _ _ ε hy hε
  have hk : k ≠ 0 := fun e =>
    hns ((hS A.G1 A.G1 (galoisSemidirect A.ρ1) X.F (galoisSemidirectRight A.ρ1) (semidirectKernelEquiv A.ρ1) A.ρ1 X.n X.x hy.2.1 hs).1 (a5.2 e))
  obtain ⟨T', l1, l2⟩ := hV X A k G ε C u hk a1 a2 a3 hε a4
  obtain ⟨θ, hθ⟩ := hE X A c0 T T' hn hat hT l1 l2
  exact hF X A T.toPre0AtEveryPrime T'.toPre0AtEveryPrime θ hT hθ l2

theorem coreStatement_of_intermediate_atEveryPrime (h : ProPCurveIsomorphisms.InAtEveryPrime p) (hN : MarkedGraphOfGroups.NodalStatementAtEveryPrime p) (hE : Emb_Cut_atEveryPrime p) (hF : Fin_Cut_atEveryPrime p) (hV : Vtx_Cut_atEveryPrime p)
    (hS : NoStableClassFormsEquivalent p) (hH : Hyp_Cut p) (hR : Red_Cut_atEveryPrime p) (hZ : ProPCurveIsomorphisms.Zen_Cut_atEveryPrime p) (hU : ProPCurveIsomorphisms.StableOpenNormalSubgroups₂AtEveryPrime p)
    (hQ : ProPCurveIsomorphisms.Res_Cut_atEveryPrime p) : CoreStatement₂AtEveryPrime p := by
  intro X A c0 T hat hT
  obtain ⟨N, n1, cc, tt, n2⟩ := (hZ X).2.2.2
  obtain ⟨V, v1, v2, v3, -⟩ := (hU X A).1 N n1
  obtain ⟨Y, B, ι, c1, s1, -, s3, s4⟩ := (hU X A).2 c0 V hat v2 v3
  obtain ⟨T1, -, t1, -⟩ := hQ X Y A B ι T s1 hT
  exact hR X Y A B ι s1 (noStableClass_of_full_of_two_le_atEveryPrime h hN hE hF hV hS hH Y B c1 T1
    (s4 ⟨cc, tt, fun i k e ⟨v, hv, r⟩ => n2 i k e ⟨v, v1 hv, r⟩⟩) s3 t1)

theorem smoothCurveGroupNoNode_of_curveGivesTower_atEveryPrime (h : ProPCurveIsomorphisms.InAtEveryPrime p) (hC : CoreStatement₂AtEveryPrime p) (hQ : ProPCurveIsomorphisms.CuspSectionOpenSubgroupAtEveryPrime p) (hP : ProPCurveIsomorphisms.Plc_Cut p)
    (hU : ProPCurveIsomorphisms.CurveStatementAtEveryPrime p) : SmoothCurveGroupNoNodeAtEveryPrime p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x ho hn h3 hX
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, hX⟩ := (ProPCurveIsomorphisms.isCurve1_iff p ρ1 x g).1 hX
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    hQ hp G1 F ρ1 g n x M b S π a ε ⟨0, hn⟩ hX ho h3
  obtain ⟨⟨ac, hac⟩, -⟩ := hP M F n y b S π ε a8 a9 a10
  obtain ⟨T, -, hF, -, -⟩ :=
    hU _ (ProPCurveIsomorphisms.ProPIsomorphismAssembly.cuspSectionArithActionAtEveryPrime h.w.w.ex a3 a4 a7 a5 a6) M b S π ε s ac hX.1.le a8 a9 a10 a11 a12 hac
  have k : NoStableNoncuspidalProcyclic p ρ3 y := hC _ (ProPCurveIsomorphisms.ProPIsomorphismAssembly.cuspSectionArithActionAtEveryPrime h.w.w.ex a3 a4 a7 a5 a6) ⟨0, hn⟩ T a7 hF
  rintro c hc hx ⟨H, h1, h2⟩
  refine k c hc (fun e => hx (mem_cusp_of_isConj a2 e)) ⟨H, h1, fun σ hσ => ?_⟩
  obtain ⟨t, ht⟩ := h2 ⟨σ, a1 σ.2⟩ hσ
  obtain ⟨-, u, hu⟩ := a13 σ ⟨σ, a1 σ.2⟩ rfl
  refine ⟨u * t, ?_⟩
  rw [hu, procyclic_conj_eq_of_eq₂ u ht]
  simp [mul_assoc]

theorem curveGroupIsMarkedExtension_of_noNode_atEveryPrime (h : ProPCurveIsomorphisms.InAtEveryPrime p) (hC : SmoothCurveGroupNoNodeAtEveryPrime p) (hS : NoStableClassFormsEquivalent p) (hW : ExtensionHypothesisOfSection p) (hE : CurveGroupHasMarkedSection p) :
    CurveGroupIsMarkedExtensionAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n x ho hπ hs hn h3 hX
  haveI : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπ).isCompact
  obtain ⟨hM, G3, H0, ρ3, ρ, a1, a2, a3⟩ := hE Γ E π g n x ho hπ hs hX
  obtain ⟨α, β, y, b1, -, b2, -, b3, b4, -⟩ := h.conv hp G3 H0 π.ker ρ3 ρ g n x ⟨0, hn⟩ h3 a2 a3
  exact ⟨b2.1.2.2.1, ⟨α, β, y, b1, b2.2.1⟩, hM, hW Γ G3 H0 E π.ker π _ ρ3 ρ hπ a1 a2 b3 b4,
    (hS Γ G3 E π.ker π _ ρ3 n x hπ a1).2 (hC hp G3 π.ker ρ3 g n x a1.1 hn h3 a3)⟩

end

end AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
