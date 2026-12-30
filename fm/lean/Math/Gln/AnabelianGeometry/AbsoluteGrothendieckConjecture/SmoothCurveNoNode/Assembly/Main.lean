import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup

namespace AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
  AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem noStableClass_of_full_of_two_le (h : ProPCurveIsomorphisms.In p) (hN : MarkedGraphOfGroups.NodalStatement p) (hE : Emb_Cut p) (hF : Fin_Cut p) (hV : Vtx_Cut p)
    (hS : NoStableClassFormsEquivalent p) (hH : Hyp_Cut p) (X : Ctx p) (A : Arith X) (c0 : Fin X.n) (T : Pre A) (hn : 2 ≤ X.n)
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
  exact hF X A T.toPre0 T'.toPre0 θ hT hθ l2

theorem coreStatement_of_intermediate (h : ProPCurveIsomorphisms.In p) (hN : MarkedGraphOfGroups.NodalStatement p) (hE : Emb_Cut p) (hF : Fin_Cut p) (hV : Vtx_Cut p)
    (hS : NoStableClassFormsEquivalent p) (hH : Hyp_Cut p) (hR : Red_Cut p) (hZ : ProPCurveIsomorphisms.Zen_Cut p) (hU : ProPCurveIsomorphisms.StableOpenNormalSubgroups₂ p)
    (hQ : ProPCurveIsomorphisms.Res_Cut p) : CoreStatement₂ p := by
  intro X A c0 T hat hT
  obtain ⟨N, n1, cc, tt, n2⟩ := (hZ X).2.2.2
  obtain ⟨V, v1, v2, v3, -⟩ := (hU X A).1 N n1
  obtain ⟨Y, B, ι, c1, s1, -, s3, s4⟩ := (hU X A).2 c0 V hat v2 v3
  obtain ⟨T1, -, t1, -⟩ := hQ X Y A B ι T s1 hT
  exact hR X Y A B ι s1 (noStableClass_of_full_of_two_le h hN hE hF hV hS hH Y B c1 T1
    (s4 ⟨cc, tt, fun i k e ⟨v, hv, r⟩ => n2 i k e ⟨v, v1 hv, r⟩⟩) s3 t1)

theorem mem_cusp_of_isConj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} {x y : Fin n → F}
    (h : ∀ c : Fin n, IsConj (x c) (y c)) {d : F} (hd : d ∈ Cusp y) : d ∈ Cusp x := by
  obtain ⟨c, t, ht⟩ := hd
  obtain ⟨u, hu⟩ := isConj_iff.1 (h c)
  refine ⟨c, t * u, ?_⟩
  rw [← hu] at ht
  simpa [mul_assoc] using ht

theorem procyclic_conj_eq_of_eq₂ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (u : F) {a b : F}
    (h : Cyc a = Cyc b) : Cyc (u * a * u⁻¹) = Cyc (u * b * u⁻¹) := by
  ext z
  rw [cyc_conj_iff, cyc_conj_iff, h]

theorem smoothCurveGroupNoNode_of_curveGivesTower (h : ProPCurveIsomorphisms.In p) (hC : CoreStatement₂ p) (hQ : ProPCurveIsomorphisms.CuspSectionOpenSubgroup p) (hP : ProPCurveIsomorphisms.Plc_Cut p)
    (hU : ProPCurveIsomorphisms.CurveStatement p) : SmoothCurveGroupNoNode p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x ho hn h3 hX
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, hX⟩ := (ProPCurveIsomorphisms.isCurve1_iff p ρ1 x g).1 hX
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    hQ hp G1 F ρ1 g n x M b S π a ε ⟨0, hn⟩ hX ho h3
  obtain ⟨⟨ac, hac⟩, -⟩ := hP M F n y b S π ε a8 a9 a10
  obtain ⟨T, -, hF, -, -⟩ :=
    hU _ (ProPCurveIsomorphisms.ProPIsomorphismAssembly.cuspSectionArithAction h.w.w.ex a3 a4 a7 a5 a6) M b S π ε s ac hX.1.le a8 a9 a10 a11 a12 hac
  have k : NoStableNoncuspidalProcyclic p ρ3 y := hC _ (ProPCurveIsomorphisms.ProPIsomorphismAssembly.cuspSectionArithAction h.w.w.ex a3 a4 a7 a5 a6) ⟨0, hn⟩ T a7 hF
  rintro c hc hx ⟨H, h1, h2⟩
  refine k c hc (fun e => hx (mem_cusp_of_isConj a2 e)) ⟨H, h1, fun σ hσ => ?_⟩
  obtain ⟨t, ht⟩ := h2 ⟨σ, a1 σ.2⟩ hσ
  obtain ⟨-, u, hu⟩ := a13 σ ⟨σ, a1 σ.2⟩ rfl
  refine ⟨u * t, ?_⟩
  rw [hu, procyclic_conj_eq_of_eq₂ u ht]
  simp [mul_assoc]

theorem curveGroupIsMarkedExtension_of_noNode (h : ProPCurveIsomorphisms.In p) (hC : SmoothCurveGroupNoNode p) (hS : NoStableClassFormsEquivalent p) (hW : ExtensionHypothesisOfSection p) (hE : CurveGroupHasMarkedSection p) :
    CurveGroupIsMarkedExtension p := by
  intro hp Γ E _ _ _ _ _ _ π g n x ho hπ hs hn h3 hX
  haveI : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπ).isCompact
  obtain ⟨hM, G3, H0, ρ3, ρ, a1, a2, a3⟩ := hE Γ E π g n x ho hπ hs hX
  obtain ⟨α, β, y, b1, -, b2, -, b3, b4, -⟩ := h.conv hp G3 H0 π.ker ρ3 ρ g n x ⟨0, hn⟩ h3 a2 a3
  exact ⟨b2.1.2.2.1, ⟨α, β, y, b1, b2.2.1⟩, hM, hW Γ G3 H0 E π.ker π _ ρ3 ρ hπ a1 a2 b3 b4,
    (hS Γ G3 E π.ker π _ ρ3 n x hπ a1).2 (hC hp G3 π.ker ρ3 g n x a1.1 hn h3 a3)⟩

theorem smoothCurveExtensionNoNode_of_isMarkedExtension (hC : CurveGroupIsMarkedExtension p) : SmoothCurveExtensionNoNode p := fun hp Γ E _ _ _ _ _ _ π g n x a1 a2 a3 a4 a5 a6 =>
  (hC hp Γ E π g n x a1 a2 a3 a4 a5 a6).2.2.2.2

theorem curveGroupIffMarkedExtension_of_localTheorem (hC : CurveGroupIsMarkedExtension p) (hT : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p) : MarkedExtensionIsCurveGroupIff p :=
  fun hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 =>
    ⟨fun k => hT hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 k.1 k.2,
      fun k => (hC hp Γ E π g n x a1 a2 a3 a5.1 a5.2.1 k).2.2.2⟩

theorem curveGroupIffCuspSection_of_noNode (h : ProPCurveIsomorphisms.In p) (hl : PuncturedLineInertia.LangStatement p) (hL : ProPCurveIsomorphisms.LocalTheoremPositiveCusps p) (hC : SmoothCurveGroupNoNode p) :
    CurveGroupEquivalence p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hP hM hE hA
  have ha : CurveSurfaceGroup.Act p ρ1 ρ := ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1⟩
  constructor
  · rintro ⟨h1, h2, hN⟩
    obtain ⟨k1, k2, k3⟩ := CurveSurfaceGroup.as_marked hE
    exact hL G1 H0 F ρ1 ρ g n α β x c0 ⟨⟨hp, k1, hP, CurveSurfaceGroup.freeP_of_markSys hM, k2, h1⟩, hM, k3⟩ h2 hE
      (hl G1 H0 F ρ1 ρ ha (CurveSurfaceGroup.as_fg F hP (CurveSurfaceGroup.freeP_of_markSys hM)) h1) hA hN
  · intro hX
    obtain ⟨_, _, _, -, -, h1, -, -, h2, -⟩ := h.conv hp G1 H0 F ρ1 ρ g n x c0 hM.2.1 ha hX
    exact ⟨h1.1.2.2.2.2.2, h2, hC hp G1 F ρ1 g n x hE.1 hM.1 hM.2.1 hX⟩

theorem existsCurveGroupWithCuspSection_of_noNode (hI : CurveSurfaceGroup.ExistsMarkedExtensionInstance p) (hC : SmoothCurveGroupNoNode p) : ExistsCurveGroupInstance p := by
  intro hp g n c0 h3
  obtain ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, α, β, x, a1, a2, a3, a4, a5, a6⟩ := hI hp g n c0 h3
  exact ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, α, β, x, a1, a2, a3, a4, a5,
    hC hp G1 F ρ1 g n x a3.1 a1.2.1.1 h3 a6, a6⟩

theorem existsCurveGroupExtension_of_cuspSection (hI : ExistsCurveGroupInstance p) (hS : NoStableClassFormsEquivalent p) (hH : Hyp_Cut p) : SurfaceGroupExample p := by
  intro hp g n hn h3
  obtain ⟨G1, H0, F, i1, i2, i3, i4, i5, i6, ρ1, ρ, α, β, x, a1, a2, a3, a4, -, a6, -⟩ := hI hp g n ⟨0, hn⟩ h3
  obtain ⟨j1, j2, j3, j4, hs, hy⟩ := hH G1 H0 F ρ1 ρ g n α β x a1.1.2.2.1 a1.2.1 a3 a4 a2
  exact ⟨G1, galoisSemidirect ρ1, inferInstance, inferInstance, j1, j2, j3, j4, galoisSemidirectRight ρ1, _, _, _, hy,
    (hS G1 G1 (galoisSemidirect ρ1) F (galoisSemidirectRight ρ1) (semidirectKernelEquiv ρ1) ρ1 n x hy.2.1 hs).2 a6⟩

end
end AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
