import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.Functoriality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_fun_atEveryPrime (h0 : ClosedSurfaceGroupFunctorialityAtEveryPrime p) : TreeFunctorialityCommonUnitAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g α β Γ' E' _ _ _ _ _ _ π' g' α' β' k k' G G' Θ φ hH hH' hG hN hG' hN' hΘ h
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hφ := as_cont Θ φ hΘ h
  have hs := as_symm_cont φ hφ
  have hM : MkBy p (nl π.ker) (nl π'.ker) φ (1 : ℤ_[p]ˣ) := fun j => j.elim0
  refine h0 hp _ g α β _ g' α' β' k k' G G' φ hH.2.2.2.1 hH.2.2.2.2.1 hH'.2.2.2.2.1 hG hG' hφ
    (fun e => as_node Θ φ hφ h hM hN hN' e (hG.2.1.1 e).1 (hG.2.1.1 e).2) fun e' => ?_
  obtain ⟨e, he⟩ := as_node Θ.symm φ.symm hs (fun y => Θ.injective (by
    rw [← h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])) (as_mk_symm hφ hM) hN' hN e'
    (hG'.2.1.1 e').1 (hG'.2.1.1 e').2
  refine ⟨e, conjCyc_symm₂ ?_⟩
  simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : π.ker →* π'.ker) hφ he

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ}
    {α β : Fin g → (⊤ : Subgroup π.ker)} {G : CuspidalGraphOfGroups π.ker k 0}

theorem exists_graphIso_conjNormal_secondHomology_atEveryPrime (h0 : TreeFunctorialityCommonUnitAtEveryPrime p) (hL : FlagExponentActsOnSecondHomologyAtEveryPrime p) (hp : 2 ≤ p) (hH : IsInertiaCyclotomicSurfaceExtension p π α β)
    (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c) (e : E) :
    ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G), G.NatBy p G (MulAut.conjNormal e) u I ∧
      ActsOnSecondHomologyBy p α β (MulAut.conjNormal e) u := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨u, I, h⟩ := h0 hp Γ E π g α β Γ E π g α β k k G G (MulAut.conj e) (MulAut.conjNormal e)
    hH hH hG hN hG hN ((continuous_const.mul continuous_id).mul continuous_const) (fun y => rfl)
  exact ⟨u, I, h, hL hp _ g α β k G _ u I hH.2.2.2.1 hH.2.2.2.2.1 hG (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π e) h⟩

theorem exists_graphIso_conjNormal_of_cyclotomicSurfaceExtension_atEveryPrime (h0 : TreeFunctorialityCommonUnitAtEveryPrime p) (hL : FlagExponentActsOnSecondHomologyAtEveryPrime p) (hp : 2 ≤ p) (hH : IsCyclotomicSurfaceExtension p π α β)
    (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c) (e : E) :
    ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨u, I, h1, h2⟩ := exists_graphIso_conjNormal_secondHomology_atEveryPrime h0 hL hp (inertiaHypotheses_of_closedHypotheses hH) hG hN e
  obtain ⟨l, l', a1, a2, a3⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hH.2.2.2.2.1
  have h3 := (h2 l l' a1 a2).symm.trans (hH.2.2.2.2.2.1 e l l' a1 a2)
  rw [a3, mul_one, mul_one] at h3
  exact ⟨I, fun j => j.elim0, h3 ▸ h1⟩

end

theorem as_tree_atEveryPrime (hN : ExistsNodeFamilyClosedSurfaceGroupAtEveryPrime p) (hPre : ExistsGraphOfNodeFamilyAtEveryPrime p) (hPs : Pres_Cut p) (hMk : ExistsMarkedNodeGraphAtEveryPrime p) (hR : NodeGraphRigidityAtEveryPrime p)
    (hF : TreeFunctorialityCommonUnitAtEveryPrime p) (hL : FlagExponentActsOnSecondHomologyAtEveryPrime p) : TreeWithCharacterActionAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hH hX
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hP := hH.2.2.2.1
  have hM := hH.2.2.2.2.1
  obtain ⟨k, c, h4, h3⟩ := hN hp Γ E π g α β hH
  have hk : 0 < k := by
    obtain ⟨z, hz, hf⟩ := hX
    obtain ⟨e, -⟩ := (h3 z hz (not_mem_cusp_nl z)).1 hf
    exact e.pos
  obtain ⟨G0, a1, a2, a3, a5, a4⟩ := hPre hp _ g α β k c h4 hk
  obtain ⟨G, b1, b2, b3, b6, b4, b5⟩ := hMk hp _ g α β k G0 hP hM a1 a2 a3 (hPs _ k G0 hP a1 a2 a5)
  have hc : ∀ e : Fin k, ConjCyc (c e) (G.c e) := fun e => by
    obtain ⟨t, ht⟩ := a4 e
    exact ⟨t, (b5 e).trans ht⟩
  have hG : G.Good p (nl π.ker) g := by
    refine ⟨b1, ⟨fun e => ?_, fun e e' hne h => h4.2.2.2.1 e e' hne
      (conjCyc_trans (hc e) (conjCyc_trans h (conjCyc_symm₂ (hc e'))))⟩, b2, b3, b6, b4⟩
    obtain ⟨t, ht⟩ := hc e
    exact ⟨ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq ht (maxCyc_conj_of_maxCyc t (h4.2.2.1 e)), not_mem_cusp_nl _⟩
  have hNo : Nodes π (nl π.ker) G.c := fun z hz hx => (h3 z hz hx).trans (exists_congr fun e =>
    ⟨fun h => conjCyc_trans (conjCyc_symm₂ (hc e)) h, fun h => conjCyc_trans (hc e) h⟩)
  exact ⟨k, G, hk, hG, hR hp _ g α β k G hP hM b1 hG.2.1 b2 b6, hNo, exists_graphIso_conjNormal_secondHomology_atEveryPrime hF hL hp hH hG hNo⟩

theorem vertexStabilisersAreCurveGroups_of_stabilisers_atEveryPrime (hS : VertexAndFlagStabilisersAtEveryPrime p) (hC : ExistsCurvesAtVerticesAtEveryPrime p) : VertexStabilisersAreCurveGroupsAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g α β k G ε hH hG hN hε
  obtain ⟨-, -, h1, h2, -, h3, -⟩ := hS hp Γ E π g α β k G hH hG hN
  exact ⟨h1, h2, fun v => (h3 v).2, hC (malnormal_main p) hS hp Γ E π g α β k G ε hH hG hN hε⟩

theorem nodalTheoremClosed_of_tree_atEveryPrime (hT : TreeWithCharacterActionAtEveryPrime p) (hS : VertexAndFlagStabilisersAtEveryPrime p) (hV : VertexStabilisersAreCurveGroupsAtEveryPrime p) : NodalTheoremClosedAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g α β ε hH hX hε
  obtain ⟨k, G, hk, hG, hR, hN, -⟩ := hT hp Γ E π g α β (inertiaHypotheses_of_closedHypotheses hH) hX
  exact ⟨k, G, hk, hG, hR, hN, fun e => ((hS hp Γ E π g α β k G hH hG hN).2.1 e).imp fun I h => h.2.1,
    hV hp Γ E π g α β k G ε hH hG hN hε⟩

end

end AbsoluteGrothendieck.NodalSurfaceGroup
