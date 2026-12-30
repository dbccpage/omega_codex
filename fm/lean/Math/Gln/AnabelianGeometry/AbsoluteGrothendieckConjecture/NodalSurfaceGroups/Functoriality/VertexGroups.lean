import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.Rigidity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleEdgeClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.StabiliserImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.CrossedMapNotCoboundary

namespace AbsoluteGrothendieck.NodalSurfaceGroup.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F']
  [T2Space F'] [TotallyDisconnectedSpace F'] {g g' k k' : ℕ} {α β : Fin g → (⊤ : Subgroup F)}
  {G : CuspidalGraphOfGroups F k 0} {G' : CuspidalGraphOfGroups F' k' 0}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem fn_flag (hS : G.Str p (nl F)) (v : Fin (G.r + 1)) : ∃ b : GraphFlag k 0, G.vx b = v :=
  ⟨_, (G.ev v ⟨0, (hS.1 v).2.1.1⟩).2⟩

theorem fn_into (hp : p ≠ 2) (hP : ProP p F) (hM : SurfSys p ⊤ g α β) (hG : G.Good p (nl F) g)
    (hG' : G'.Good p (nl F') g') (φ : F ≃* F') (hφ : Continuous φ) (ε : Fin k ≃ Fin k')
    (hcc : ∀ e : Fin k, ConjCyc (G'.c (ε e)) (φ (G.c e))) (v : Fin (G.r + 1)) :
    ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w := by
  have hP' := fn_prop p φ hφ hP
  obtain ⟨⟨e0, -⟩ | j, -⟩ := fn_flag hG.1 v
  swap
  · exact j.elim0
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, hst, -, -, hoe⟩ :=
    Pt.pt_tree hP hG.1 hG.2.2.1 hG.2.2.2.2.1 e0
  obtain ⟨V', _, _, _, _, _, _, o', t', w', hT', hst', hsurj', -⟩ :=
    Pt.pt_tree hP' hG'.1 hG'.2.2.1 hG'.2.2.2.2.1 (ε e0)
  have hRed := fn_red G.c o t w G.D G.vo G.vt G.t hst (fun e => (hoe e).1) (fun e => (hoe e).2)
    (fun a z h => vertex_group_not_le_procyclic hp hP hG.1 a z h)
  have hN := Pt.rn_main p F k G.c V o t hP hT hRed
  obtain ⟨v', hv'⟩ := mv2_main p F g α β k G.c V o t F' k' G'.c V' o' t' φ ε hP hM hT
    (fun e => (hG.2.1.1 e).1) hN hT' hφ hcc (w v)
  obtain ⟨b, f, rfl⟩ := hsurj' v'
  refine ⟨b, f, fun d hd => ?_⟩
  have h1 := hv' d (by rw [hst]; exact hd)
  rw [← hst', mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]

end
end AbsoluteGrothendieck.NodalSurfaceGroup.Fn
