import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.Rigidity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.EdgelessGraph

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rig_main_atEveryPrime : GraphOfGroupsRigidityAtEveryPrime p := by
  intro hp F _ _ _ _ _ _ g n α β x k G hP hM hS hCl hC hR
  rcases k with _ | k
  · exact pt_rig_zero hS hC
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, hst, -, hdis, hend⟩ := pt_tree hP hS hC hR 0
  have hmal := (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM).2.1
  have hstar := ProPTreeDecomposition.EffectiveTreeProperty.tr_star_main p F (k + 1) G.c V o t hP hT
  have hfix : ∀ (v : Fin (G.r + 1)) (f d : F), d • f • w v = f • w v ↔ f⁻¹ * d * f ∈ G.D v := by
    intro v f d
    rw [← hst, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  have hD : ∀ (v : Fin (G.r + 1)) (d : F), d • w v = w v ↔ d ∈ G.D v := fun v d => by
    rw [← hst, mem_stabilizer_iff]
  have hsame : ∀ (v v' : Fin (G.r + 1)) (f : F), f • w v = w v' → v = v' ∧ f ∈ G.D v := by
    intro v v' f h
    obtain rfl := hdis v v' f h
    exact ⟨rfl, (hD v f).1 h⟩
  have hone : ∀ (d : F) (a b : V), a ≠ b → d • a = a → d • b = b → ∃ z, (o z = a ∨ t z = a) ∧ d • z = z := by
    intro d a b hab ha hb
    have hcl : ∀ a : V, IsClosed (stabilizer F a : Set F) := fun a =>
      isClosed_eq (continuous_id.smul continuous_const) continuous_const
    obtain ⟨z, h1, h2⟩ := hstar (stabilizer F a ⊓ stabilizer F b) a b ((hcl a).inter (hcl b)) hab
      fun g hg => ⟨hg.1, hg.2⟩
    exact ⟨z, h1, h2 d ⟨ha, hb⟩⟩
  have hle : ∀ b, Cyc (G.y b) ≤ G.D (G.vx b) := fun b =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy b)) (hS.1 _).1
  refine ⟨fun v u f h => ?_, fun e v f d hd hde hf => ?_, fun e he ht => ?_, fun j v f d hd hdj hf => ?_⟩
  · by_cases hne : w v = f • w u
    · obtain ⟨h1, h2⟩ := hsame u v f hne.symm
      exact ⟨h1.symm, h2⟩
    obtain ⟨⟨e, y⟩, -, hz⟩ := hstar (G.D v) _ _ (hS.1 v).1 hne
      fun d hd => ⟨(hD v d).2 hd, (hfix u f d).2 (h d hd)⟩
    induction y using QuotientGroup.induction_on with | _ s => ?_
    exact (conj_vertex_group_not_le_procyclic_atEveryPrime hp hP hS v s⁻¹ (G.c e) fun d hd => pt_fix_edge (hz d hd)).elim
  · by_cases hne : f • w v = w (G.vt e)
    · exact Or.inl (hsame _ _ f hne)
    obtain ⟨z, h1, h2⟩ := hone d _ _ hne ((hfix v f d).2 hf) ((hD _ d).2 (hle (Sum.inl (e, true)) hde))
    obtain rfl := pt_one_edge hmal (fun e => (hCl.1 e).1) hCl.2 hd hde z h2
    rcases h1 with h1 | h1
    · rw [(hend e).1] at h1
      exact Or.inr (hsame _ _ _ (by rw [mul_smul, ← h1, inv_smul_smul]))
    · exact absurd ((hend e).2.symm.trans h1).symm hne
  · obtain ⟨A, hA⟩ := hT.2.2.2.2.2.2 1
    have h1 := hA (baseEdge G.c e)
    rw [(hend e).1, (hend e).2, he, (hD _ _).2 ht, sub_self] at h1
    exact zero_ne_one (α := ZMod p) h1
  · by_cases hne : f • w v = w (G.vx (Sum.inr j))
    · exact hsame _ _ f hne
    obtain ⟨⟨e, y⟩, -, h2⟩ := hone d _ _ hne ((hfix v f d).2 hf) ((hD _ d).2 (hle _ hdj))
    induction y using QuotientGroup.induction_on with | _ s => ?_
    obtain ⟨u, hu⟩ := hS.2.2 j
    rw [hu] at hdj
    have hx := (cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp F g n α β x hP hM).1 j
    have h3 := pt_cyc_eq hmal (hCl.1 e).1 (pt_max_conj s⁻¹ (pt_max_conj u hx))
      (fun h => hd (conj_eq_one_iff.1 h)) (pt_fix_edge h2) (pt_conj_mem s⁻¹ hdj)
    refine ((hCl.1 e).2 ⟨j, s⁻¹ * u, ?_⟩).elim
    have h4 : s⁻¹ * u * x j * (s⁻¹ * u)⁻¹ = s⁻¹ * (u * x j * u⁻¹) * s⁻¹⁻¹ := by group
    rw [h4, ← h3]
    exact grp_self _

end

end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
