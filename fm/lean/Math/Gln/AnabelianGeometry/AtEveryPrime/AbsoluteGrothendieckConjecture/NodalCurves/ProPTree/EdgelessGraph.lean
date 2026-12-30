import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.EdgelessGraph
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.MaximalProcyclic

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ MulAction

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F}

theorem conj_vertex_group_not_le_procyclic_atEveryPrime {G : CuspidalGraphOfGroups F k n} (hp : 2 ≤ p) (hP : ProP p F) (hS : G.Str p x) (v : Fin (G.r + 1)) (s c : F)
    (h : ∀ d ∈ G.D v, s * d * s⁻¹ ∈ Cyc c) : False := by
  obtain ⟨hcl, hM, -⟩ := hS.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hcl.isCompact
  refine markSys_noncommutative_atEveryPrime hp (ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP _) hM fun a b => Subtype.ext ?_
  have h1 := grp_cyc_comm (h _ a.2) (h _ b.2)
  have h2 : s * ((a : F) * b) * s⁻¹ = s * ((b : F) * a) * s⁻¹ := by
    convert h1 using 1 <;> group
  exact mul_left_cancel (mul_right_cancel h2)

end

end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
