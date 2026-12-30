import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.Rigidity

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt MulAction
noncomputable section

theorem mem_cj_iff_inv_mul_mul_mem {F : Type} [Group F] {f : F} {X : Subgroup F} {a : F} : a ∈ cj f X ↔ f⁻¹ * a * f ∈ X :=
  ⟨by rintro ⟨b, hb, rfl⟩; simpa [mul_assoc] using hb, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩

variable (p : ℕ) [Fact p.Prime]

theorem le_edgeGroup_of_fixes_two_vertices : Fix_Cut p := by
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
end AbsoluteGrothendieck.LevelTreeComparison.Gd
