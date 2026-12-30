import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EdgeMatching.TrivialLegs

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem matching_systems_of_match (hE : Exp_Cut) (hM : Match_Cut p) : Mat_Cut p := by
  intro F _ _ _ _ _ _ g k α β S D y hy t hP hS hv he hC
  let Y : GraphFlag k (S.r + 1) → F := Sum.elim (fun a => y (Sum.inl a)) fun _ => 1
  have hY : ∀ b : GraphFlag k (S.r + 1), Y b ∈ D ((shapeWithTrivialLegs S).vx b) := by
    rintro (a | j)
    · exact hy (Sum.inl a)
    · exact one_mem _
  have hU : ∀ b : GraphFlag k 0, Y (leglessFlagInclusion _ b) = y b := by
    rintro (a | j)
    · rfl
    · exact j.elim0
  obtain ⟨u, hu, s, a, a1, z, b0, ht, hW, hc, hR, hT, h0, hd⟩ := hM F k (S.r + 1) (shapeWithTrivialLegs S) (fun _ => 1) D Y hY t 0
    (fun v => ⟨(hv v).1, (hS.2 v).trans (Nat.le_succ _), sys_snoc_one (y := S.yv D y hy v)
      (Subtype.ext (congrArg Y (shapeWithTrivialLegs_ev_last S v))) (fun j => Subtype.ext ((congrArg Y (trivialLegs_ev_castSucc S v j)).trans (hU _)))
      (hv v).2⟩) he (fun j => ⟨1, (procyclic_conj_onto_iff _ _ _).2 (congrArg Cyc (by simp [Y]))⟩) hC
  have hx := ex_of_tree_edges_of_trivial_leg hE hP hW hc hS.1 hR hT h0
  have hu1 : ∀ b : GraphFlag k 0, u (leglessFlagInclusion _ b) ∈ D (S.vx b) := fun b => trivialLegs_vertex_eq_vx S b ▸ hu (leglessFlagInclusion _ b)
  have hz : ∀ v : Fin (S.r + 1), z v (Fin.last (S.nv v)) = 1 := by
    intro v
    obtain ⟨f, hf⟩ := hW.2.2 v
    have h1 := procyclic_coord_eq_of_eq ((shapeWithTrivialLegs S).gr D u hu s a a1 z) v (hW.1 v).2.2.2 (Fin.last (S.nv v))
    have h2 : ((yG ((shapeWithTrivialLegs S).gr D u hu s a a1 z) v (Fin.last (S.nv v)) : D v) : F) = u (Sum.inr v) :=
      congrArg u (shapeWithTrivialLegs_ev_last S v)
    have h3 : Cyc (u (Sum.inr v)) = Cyc (1 : F) := hf.trans (by rw [mul_one, mul_inv_cancel])
    refine Subtype.ext (eq_one_of_mem_cyc_one ?_)
    rw [← h3, ← h2]
    exact h1 ▸ self_mem_procyclic₂ _
  refine ⟨fun b => u (leglessFlagInclusion _ b), hu1, s, a, a1, fun v j => z v j.castSucc,
    ⟨fun v => ⟨(hv v).1, hS.2 v, (gens_iff_castSucc_of_last_eq_one _ _ (hz v)).1 (hW.1 v).2.2.1, ?_⟩, hW.2.1, fun j => j.elim0⟩, hc, hx, ?_⟩
  · refine Eq.trans (congrArg Cyc (funext fun j => Subtype.ext ?_)) (cyc_castSucc_eq_of_cyc_eq (hW.1 v).2.2.2)
    exact (congrArg u (trivialLegs_ev_castSucc S v j)).symm
  · rintro (b | j)
    · exact hd (Sum.inl b)
    · exact j.elim0

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
