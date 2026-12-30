import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.FreeFlags

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
noncomputable section

theorem eq_of_prod_eq_of_eq_off_index {P : Type} [Group P] : ∀ {m : ℕ} (x x' : Fin m → P) (i : Fin m), (∀ j, j ≠ i → x j = x' j) →
    (List.ofFn x).prod = (List.ofFn x').prod → x i = x' i
  | 0, _, _, i, _, _ => i.elim0
  | m + 1, x, x', i, h, hp => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons] at hp
    induction i using Fin.cases with
    | zero =>
      have : (fun j : Fin m => x j.succ) = fun j : Fin m => x' j.succ := funext fun j => h _ (Fin.succ_ne_zero j)
      rw [this] at hp
      exact mul_right_cancel hp
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm] at hp
      exact eq_of_prod_eq_of_eq_off_index (fun j : Fin m => x j.succ) (fun j : Fin m => x' j.succ) i
        (fun j hj => h _ fun e => hj (Fin.succ_injective _ e)) (mul_left_cancel hp)

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}
  {j0 : Fin n} {b0 : Fin (G.r + 1) → GraphFlag k n} {ht : Fin (G.r + 1) → ℕ} {P : Type} [Group P] {c : Fin k → ℕ}
  {a a' : ∀ v : Fin (G.r + 1), Fin (G.gv v) → P} {ξ ξ' : GraphFlag k n → P} {s : Fin k → P}

theorem flip_value_eq_of_graphRelations (hc : ∀ i : Fin k, (c i).Coprime (Nat.card P)) (h : SatisfiesGraphRelations G c a a' ξ s) (h' : SatisfiesGraphRelations G c a a' ξ' s)
    (b : GraphFlag k n) (hb : ξ b = ξ' b) : ξ (MarkedGraphOfGroups.flip b) = ξ' (MarkedGraphOfGroups.flip b) := by
  rcases b with ⟨e, t⟩ | j
  · have e1 := (h.2 e).trans (h'.2 e).symm
    cases t
    · rw [hb] at e1
      exact mul_left_cancel e1
    · rw [hb] at e1
      exact (powCoprime (hc e).symm).injective (mul_left_cancel (mul_right_cancel (mul_right_cancel e1)))
  · exact hb

theorem system_eq_of_eq_on_freeFlags (hR : Root G j0 b0 ht) (hc : ∀ i : Fin k, (c i).Coprime (Nat.card P)) (h : SatisfiesGraphRelations G c a a' ξ s)
    (h' : SatisfiesGraphRelations G c a a' ξ' s) (hf : ∀ b, Free G j0 b0 b → ξ b = ξ' b) : ξ = ξ' := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ v, ht v ≤ M := ⟨Finset.univ.sup ht, fun v => Finset.le_sup (Finset.mem_univ v)⟩
  have main : ∀ (m : ℕ) (v : Fin (G.r + 1)), M - ht v = m → ∀ b, G.vx b = v → ξ b = ξ' b := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro v hm
    have h1 : ∀ b, G.vx b = v → b ≠ b0 v → ξ b = ξ' b := by
      intro b hb hne
      rcases b with ⟨e, t⟩ | j
      · by_cases he : IsTreeEdge G b0 e
        · obtain ⟨w, t', hw⟩ := he
          have hwr : w ≠ G.vx (Sum.inr j0) := fun hr => by rw [hr, hR.2.1] at hw; cases hw
          have hed : flagEdgeOrLeg (b0 w) = flagEdgeOrLeg (Sum.inl (e, t) : GraphFlag k n) := by rw [hw]; rfl
          rcases flag_eq_or_eq_flip_of_edge_eq hed with h2 | h2
          · have : v = w := by rw [← hb, h2, hR.1]
            exact absurd (by rw [this]; exact h2) hne
          · have a1 : ht (G.vx (MarkedGraphOfGroups.flip (b0 w))) < ht w := hR.2.2 w hwr
            rw [← h2, hb] at a1
            have a2 := hM w
            rw [h2]
            exact flip_value_eq_of_graphRelations hc h h' _ (ih (M - ht w) (by omega) w rfl _ (hR.1 w))
        · have := hf _ (Or.inr ⟨e, he, rfl⟩)
          cases t
          · exact this
          · exact flip_value_eq_of_graphRelations hc h h' _ this
      · refine hf _ (Or.inl ⟨j, ?_, rfl⟩)
        rintro rfl
        exact hne (by rw [← hb, hR.2.1])
    intro b hb
    by_cases hne : b = b0 v
    · have e1 := (h.1 v).trans (h'.1 v).symm
      have := eq_of_prod_eq_of_eq_off_index _ _ ((G.ev v).symm ⟨b, hb⟩) (fun j hj => h1 _ (G.ev v j).2 fun e2 => hj
        ((Equiv.eq_symm_apply _).2 (Subtype.ext (e2.trans hne.symm)))) (mul_left_cancel e1)
      simpa using this
    · exact h1 b hb hne
  exact funext fun b => main _ _ rfl b rfl

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
