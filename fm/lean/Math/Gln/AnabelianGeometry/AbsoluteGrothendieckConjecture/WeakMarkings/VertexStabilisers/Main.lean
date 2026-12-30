import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.WeightCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.NoSectionCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.VertexCuspMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.SecondHomologyCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.FlagStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.Curves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.ConverseFixedGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Main

namespace AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.CharacterOnH2FromWeights (HypW)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ}
  {α β : Fin g → (⊤ : Subgroup π.ker)} {G : CuspidalGraphOfGroups π.ker k 0}

theorem gm_open (hH : HypW p π α β) (hop : IsOpen (E1 G : Set E)) (v : Fin (G.r + 1))
    (h1 : (VertexStabiliser₂ G v).map π = (E1 G).map π) : IsOpen (vertexStabilizerImage G v : Set (padicAbsGaloisGroup p)) := by
  change IsOpen ((prj π (VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p))
  have e1 : ((prj π (VertexStabiliser₂ G v)).range : Set (padicAbsGaloisGroup p)) = Subtype.val '' ((E1 G).map π : Set Γ) := by
    rw [← h1]
    ext s
    exact ⟨fun ⟨a, ha⟩ => ⟨_, ⟨a, a.2, rfl⟩, ha⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  rw [e1]
  refine hH.1.isOpenMap_subtype_val _ ?_
  have : (E1 G).FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ hop
    exact Subgroup.finiteIndex_of_finite_quotient
  have : ((E1 G).map π).FiniteIndex :=
    ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := E1 G)
      (Nat.eq_zero_of_zero_dvd (by have q := Subgroup.index_map_dvd (E1 G) hH.2.2.1; rwa [h] at q))⟩
  refine Subgroup.isOpen_of_isClosed_of_finiteIndex (G := Γ) ((E1 G).map π) ?_
  rw [Subgroup.coe_map]
  exact ((Subgroup.isClosed_of_isOpen _ hop).isCompact.image hH.2.1).isClosed
end

variable (p)

theorem nodeGivesChiOnH2_of_weakHypothesesSuffice (hW : WeakStatement p) : NodeGivesChiOnH2 p := by
  intro hp Γ E _ _ _ _ _ _ π g a b hH h1 hX
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hP := hH.2.2.2.1
  have hS := hH.2.2.2.2.1
  obtain ⟨k, G, -, hG, hR, hN, hu⟩ := CharacterOnH2FromWeights.treeFromWeightsAndNode_holds p hp Γ E π g a b hH h1 hX
  obtain ⟨U, hU, hχ⟩ := (CharacterOnH2FromWeights.inertiaChiOnH2Iff_holds p hp Γ E π g a b hH).1.1 h1
  choose u I hI hu using hu
  obtain ⟨c, hc, hcu⟩ := exists_continuous_character_on_H2 hH u hu
  obtain ⟨hop, hvx, hfl⟩ := flag_stabiliser_pw_and_vertex_decomposition hp hH hG hR u I hI
  obtain ⟨⟨w, hw⟩, -⟩ := hG.2.2.2.2.2
  let v : Fin (G.r + 1) := 0
  obtain ⟨hce, hmap, hv⟩ := hvx v
  obtain ⟨hcl, hM, -⟩ := hG.1.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hcl.isCompact
  have : CompactSpace (VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 hce.isCompact
  have ho := gm_open hH hop v hmap
  have hI : ChI p (c.comp (Subgroup.inclusion (vertexStabilizerImage_le G v))) := by
    refine ⟨hc.comp (continuous_subtype_val.subtype_mk _), U, hU, fun σ k1 k2 => ?_⟩
    obtain ⟨e, he⟩ := hH.2.2.1 (Subgroup.inclusion (vertexStabilizerImage_le G v) σ)
    have k3 : ((π e : Γ) : padicAbsGaloisGroup p) = σ := congrArg Subtype.val he
    have k4 := sh_uniq hS (hu e) (hχ e (k3 ▸ k1) (k3 ▸ k2))
    rw [MonoidHom.comp_apply, ← he, hcu, ← k3]
    exact Units.ext k4
  obtain ⟨V, hV, hVc⟩ := hW hp (vertexStabilizerImage G v) (VertexStabiliser₂ G v) (vertexStabilizerProj G v) (G.gv v) (G.nv v)
    (fun i : Fin (G.gv v) => vertexGroupEquivKer hv (G.α v i)) (fun i : Fin (G.gv v) => vertexGroupEquivKer hv (G.β v i))
    (fun j : Fin (G.nv v) => vertexGroupEquivKer hv (G.z v j)) _ ho (vertexStabilizerProj_cont G v hH.2.1) (vertexStabilizerProj_surj G v)
    (proP_map (vertexGroupEquivKer hv) (vertexGroupEquivKer_cont hv) (vertexGroupEquivKer_symm_cont hv) (ProPTreeDecomposition.VertexGroupAction.proP_subgroup_of_proP p hP _))
    (marked_system_map_homeomorphic_iso (vertexGroupEquivKer hv) (vertexGroupEquivKer_cont hv) (vertexGroupEquivKer_symm_cont hv) hM)
    (mark_v hP c v hv hcl (fun f : GraphFlag k 0 => by simpa only [hcu] using hfl f) (hw v)) hI
    (we_vertexStabilizerProj hH hG v hv) (noStableNoncuspidalClass_vertexStabilizerProj hH hG hN hR hop v hv hmap)
  refine ⟨V ⊓ vertexStabilizerImage G v, hV.inter ho, fun e he => ?_⟩
  have k1 : c (π e) = padicCyclotomicChar (π e : padicAbsGaloisGroup p) := hVc ⟨_, he.2⟩ he.1
  have k2 := hu e
  rwa [← hcu, k1] at k2

theorem weightsNodeGiveCircle_of_nodeGivesChiOnH2 (h2 : NodeGivesChiOnH2 p) : WeightsNodeGiveCircle p := by
  intro hp Γ E _ _ _ _ _ _ π g a b hH h1 hX
  obtain ⟨U, hU, hχ⟩ := h2 hp Γ E π g a b hH h1 hX
  have ho : IsOpen ((U ⊓ Γ : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := hU.inter hH.1
  obtain ⟨r1, r2⟩ := sh_res ((CharacterOnH2FromWeights.inertiaChiOnH2Iff_holds p hp Γ E π g a b hH).2.1 h1) hX (U ⊓ Γ) ho inf_le_right
    fun e he => hχ e he.1
  have : CompactSpace (Over π (U ⊓ Γ)) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _
    (ho.preimage (continuous_subtype_val.comp hH.2.1))).isCompact
  obtain ⟨c, G3, s, hc, k1, k2, k3⟩ := (ClosedProPSurfaceNodal.nodeGivesCircleWithSection_holds p hp _ _ (res π (U ⊓ Γ)) g _ _ r1 r2).2
  have c1 : Continuous (kerRestrictEquiv π (U ⊓ Γ)) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hH.2.1
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p r1.2.1
  refine ⟨kerRestrictEquiv π _ c, G3, (Over π (U ⊓ Γ)).subtype.comp s,
    ⟨fun e => hc.1 ((kerRestrictEquiv π _).injective (e.trans (map_one _).symm)), fun c' hc' => ?_⟩, k1,
    continuous_subtype_val.comp k2, fun σ => ⟨(k3 σ).1, padicPower_map (kerRestrictEquiv π (U ⊓ Γ)).toMonoidHom c1 (k3 σ).2⟩⟩
  obtain ⟨d, rfl⟩ := (kerRestrictEquiv π (U ⊓ Γ)).surjective c'
  exact (procyclic_mulEquiv_le_iff _ c1 _ _).2 (hc.2 d ((procyclic_mulEquiv_le_iff _ c1 _ _).1 hc'))

theorem nodalTheoremFromNode_of_weightsNodeGiveCircle (hC : WeightsNodeGiveCircle p) : NodalTheoremFromNode p := by
  intro hp Γ E _ _ _ _ _ _ π g a b ε hH h1 hX hε
  exact CharacterOnH2FromWeights.nodalTheoremFromCircle_holds p hp Γ E π g a b ε hH (hC hp Γ E π g a b hH h1 hX) hε

end
end AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
