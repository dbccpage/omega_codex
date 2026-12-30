import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.FixingTwoVertices

namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.Gd
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Gd (mem_cj_iff_inv_mul_mul_mem)
end AbsoluteGrothendieck.ClosedGroupLevels.Gd
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt MulAction
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem le_edge_group_of_fixes_two_vertices : Fix_Cut p := by
  intro hp F _ _ _ _ _ _ g n α β x k G hP hM hG H v u f hH h1 h2
  rcases k with _ | k
  · have h0 : v = u := pt_alone hG.2.2.1 u (fun e => e.elim0) v
    subst h0
    left
    refine ⟨rfl, ?_⟩
    by_contra hf
    obtain ⟨W, hWo, hDW, hfW⟩ := pt_sep (G.D v) (hG.1.1 v).1 f hf
    classical
    have h3 := hG.2.2.1 (fun _ g => if g ∈ W then 1 else 0) (fun _ => pt_chi_lc p W hWo)
      (fun u g d hd => by
        simp only [W.mul_mem_cancel_right (hDW (pt_alone hG.2.2.1 v (fun e => e.elim0) u ▸ hd))])
      (fun e => e.elim0) v v f 1
    simp [hfW, W.one_mem] at h3
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, hst, -, hdis, -⟩ := pt_tree hP hG.1 hG.2.2.1 hG.2.2.2.2.1 0
  by_cases hne : w v = f • w u
  · obtain rfl := hdis u v f hne.symm
    exact Or.inl ⟨rfl, by rw [← hst]; exact hne.symm⟩
  obtain ⟨⟨e, y⟩, -, hz⟩ := ProPTreeDecomposition.EffectiveTreeProperty.tr_star_main p F (k + 1) G.c V o t hP hT H _ _ hH hne fun d hd =>
    ⟨by rw [← mem_stabilizer_iff, hst]; exact h1 hd, by
      have h3 := mem_cj_iff_inv_mul_mul_mem.1 (h2 hd)
      rw [← hst, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at h3
      exact h3⟩
  induction y using QuotientGroup.induction_on with | _ s => ?_
  refine Or.inr ⟨e, s, fun d hd => ?_⟩
  have h3 := pt_conj_mem s (pt_fix_edge (hz d hd))
  convert h3 using 1
  group

end
end AbsoluteGrothendieck.ClosedGroupLevels.Gd
