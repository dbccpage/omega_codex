import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EdgeMatching.Characters

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
noncomputable section

theorem ex_of_tree_edges_of_trivial_leg (hE : Exp_Cut) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {j0 : Fin n} {b0 : Fin (G.r + 1) → GraphFlag k n}
    {ht : Fin (G.r + 1) → ℕ} {p : ℕ} [Fact p.Prime] {g : ℕ} {α β : Fin g → F} (hP : PreAll α β (nl F))
    (hW : HasCompatibleGeneratingSystems G fun _ : Fin n => (1 : F)) (hC : G.Conn p) (hN : G.Cnt g) (hR : Root G j0 b0 ht)
    (hT : ∀ e : Fin k, IsTreeEdge G b0 e → EdgeRelation G e) (h0 : IsConj (G.y (Sum.inr j0)) 1) (e : Fin k) : EdgeRelation G e := by
  classical
  have hy := good_cyc (matching_at_vertex_of_wk hW)
  by_cases h1 : IsTreeEdge G b0 e
  · exact hT e h1
  have key : ∀ m : ℕ, 0 < m →
      ∃ χ : F →* Multiplicative (ZMod m), IsLocallyConstant χ ∧
        χ (zb G (Sum.inl (e, false))) = Multiplicative.ofAdd 1 ∧
        characterFlagDefect G (fun _ : Fin n => (1 : F)) χ (Sum.inl e) = 1 := by
    intro m hm
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨c, c1, c2⟩ := exists_coprime_exponents_of_wk hE hW (Multiplicative (ZMod m))
    obtain ⟨χ, u1, u2⟩ := exists_character_eq_on_edges_off_tree hP hW hC hN hR c1 c2 fun e1 => if e1 = e then Multiplicative.ofAdd 1 else 1
    refine ⟨χ, u1, (u2 e h1).trans (if_pos rfl), ?_⟩
    refine characterFlagDefect_eq_one_of_other_freeFlags hW χ u1 (by simp) hT h0 (Sum.inl e) ?_
    rintro b (⟨j, -, rfl⟩ | ⟨e1, he, rfl⟩) hne
    · exact map_leg_generator_eq_one hW χ u1 j
    · exact (u2 e1 he).trans (if_neg fun h => hne (by rw [h]; rfl))
  have h2 : (G.t e)⁻¹ * G.y (Sum.inl (e, true)) * G.t e ∈ Cyc (G.y (Sum.inl (e, false))) :=
    (mem_procyclic_conj_iff _ _ _).1 (hW.2.1 e ▸ self_mem_procyclic₂ _)
  have h3 : G.y (Sum.inl (e, false)) * ((G.t e)⁻¹ * G.y (Sum.inl (e, true)) * G.t e) = 1 := by
    refine eq_one_of_mem_procyclic_of_characters (z := zb G (Sum.inl (e, false))) (hy _ ▸ mul_mem (self_mem_procyclic₂ _) h2) fun m hm => ?_
    obtain ⟨χ, k1, k2, k3⟩ := key m hm
    refine ⟨χ, k1, k2, ?_⟩
    rw [map_mul, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
    exact k3
  have h4 : ∀ T Z W : F, T * Z * T⁻¹ * W = T * (Z * (T⁻¹ * W * T)) * T⁻¹ := fun T Z W => by group
  unfold EdgeRelation
  rw [h4, h3, mul_one, mul_inv_cancel]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.EdgeMatching
