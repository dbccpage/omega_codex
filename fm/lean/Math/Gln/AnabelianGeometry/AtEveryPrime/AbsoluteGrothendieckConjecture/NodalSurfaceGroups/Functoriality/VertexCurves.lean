import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.VertexCurves
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.VertexCurve
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.Hypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.VertexCurveTransport

namespace AbsoluteGrothendieck.NodalSurfaceGroup.Fn
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertex_curves_holds_atEveryPrime : ExistsCurvesAtVerticesAtEveryPrime p := by
  intro _ hS hp Γ E _ _ _ _ _ _ π g α β k G ε hH hG hN hε
  have hI := induced_isomorphism_inputs_hold_atEveryPrime p
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨hR, -, hop, -, -, hvx, hfl, -⟩ := hS hp Γ E π g α β k G hH hG hN
  obtain ⟨⟨u, hu⟩, -⟩ := hG.2.2.2.2.2
  have key : ∀ v : Fin (G.r + 1), ∃ (C : Cv p (G.D v) (VertexStabiliser₂ G v) (FlagAtVertex G v)) (h : ℤ_[p]ˣ),
      C.IsCurveGaloisGroup ε (inc G v) (prj π (VertexStabiliser₂ G v)) (yAt G v) (h : ℤ_[p]) (G.gv v) := by
    intro v
    obtain ⟨-, hmap, hv⟩ := hvx v
    obtain ⟨hcl, hM, -⟩ := hG.1.1 v
    have : CompactSpace (G.D v) := compactSpace_vertexGroup hH hG v
    have : CompactSpace (VertexStabiliser₂ G v) := compactSpace_vertexStabiliser_atEveryPrime hS hp hH hG hN v
    have hcv := curveHypotheses_vertexStabiliser_atEveryPrime hS hp hH hG hN v
    refine exists_curve_at_vertex_atEveryPrime hI v hv hcl hε (hu v) ?_
    exact hI.top hp (vertexStabilizerImage G v) (VertexStabiliser₂ G v) (vertexStabilizerProj G v) (G.gv v) (G.nv v)
      (fun i : Fin (G.gv v) => vertexGroupEquivKer hv (G.α v i)) (fun i : Fin (G.gv v) => vertexGroupEquivKer hv (G.β v i))
      (fun j : Fin (G.nv v) => vertexGroupEquivKer hv (G.z v j)) hcv.2.2.2.1 (vertexStabilizerProj_cont G v hH.2.1)
      (vertexStabilizerProj_surj G v)
      (proP_map (vertexGroupEquivKer hv) (vertexGroupEquivKer_cont hv) (vertexGroupEquivKer_symm_cont hv) hcv.2.2.2.2.2.1)
      (marked_system_map_homeomorphic_iso (vertexGroupEquivKer hv) (vertexGroupEquivKer_cont hv) (vertexGroupEquivKer_symm_cont hv) hM)
      (vertex_cusps_marked_extension hH.2.2.2.1 v hv hcl (fun b : GraphFlag k 0 => (hfl b).2.2.2.2.2) (hu v))
      (weightCondition_vertexStabilizer hH hG v hv) (noStableNoncuspidalClass_vertexStabilizer₂ hH hG hN hR hop v hv hmap)
  choose C h hC using key
  exact ⟨C, h, hC⟩

end

end AbsoluteGrothendieck.NodalSurfaceGroup.Fn
