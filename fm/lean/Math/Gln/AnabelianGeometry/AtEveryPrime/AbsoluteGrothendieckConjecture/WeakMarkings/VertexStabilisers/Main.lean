import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.VertexStabilisers.FlagStabilisers

namespace AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.CharacterOnH2FromWeights (HypW)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

theorem nodeGivesChiOnH2_of_weakHypothesesSuffice_atEveryPrime (hW : WeakMarkingCharacterEqChiOnOpenAtEveryPrime p) : NodeGivesChiOnH2AtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g a b hH h1 hX
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hP := hH.2.2.2.1
  have hS := hH.2.2.2.2.1
  obtain ⟨k, G, -, hG, hR, hN, hu⟩ := CharacterOnH2FromWeights.treeFromWeightsAndNode_holds_atEveryPrime p hp Γ E π g a b hH h1 hX
  obtain ⟨U, hU, hχ⟩ := (CharacterOnH2FromWeights.inertiaChiOnH2Iff_holds_atEveryPrime p hp Γ E π g a b hH).1.1 h1
  choose u I hI hu using hu
  obtain ⟨c, hc, hcu⟩ := exists_continuous_character_on_H2 hH u hu
  obtain ⟨hop, hvx, hfl⟩ := flag_stabiliser_pw_and_vertex_decomposition_atEveryPrime hp hH hG hR u I hI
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

end

end AbsoluteGrothendieck.WeakMarkings.VertexStabilisers
