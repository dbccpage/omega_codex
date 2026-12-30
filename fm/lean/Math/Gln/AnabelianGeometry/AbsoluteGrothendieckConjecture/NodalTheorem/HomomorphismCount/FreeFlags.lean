import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
noncomputable section

def flagEdgeOrLeg {k n : ℕ} : GraphFlag k n → Fin k ⊕ Fin n
  | Sum.inl (e, _) => Sum.inl e
  | Sum.inr j => Sum.inr j

theorem flag_eq_or_eq_flip_of_edge_eq {k n : ℕ} {b b' : GraphFlag k n} (h : flagEdgeOrLeg b = flagEdgeOrLeg b') : b' = b ∨ b' = MarkedGraphOfGroups.flip b := by
  rcases b with ⟨e, s⟩ | j <;> rcases b' with ⟨e', s'⟩ | j' <;> simp only [flagEdgeOrLeg] at h
  · obtain rfl := Sum.inl.inj h
    cases s <;> cases s' <;> simp [MarkedGraphOfGroups.flip]
  · cases h
  · cases h
  · obtain rfl := Sum.inr.inj h
    exact Or.inl rfl

theorem flag_flip_flip {k n : ℕ} (b : GraphFlag k n) : MarkedGraphOfGroups.flip (MarkedGraphOfGroups.flip b) = b := by
  rcases b with ⟨e, s⟩ | j <;> simp [MarkedGraphOfGroups.flip]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n}
  {j0 : Fin n} {b0 : Fin (G.r + 1) → GraphFlag k n} {ht : Fin (G.r + 1) → ℕ}

theorem leg_eq_rootLeg_of_parentFlag_eq (hR : Root G j0 b0 ht) {v : Fin (G.r + 1)} {j : Fin n} (h : b0 v = Sum.inr j) : j = j0 := by
  by_cases hv : v = G.vx (Sum.inr j0)
  · rw [hv, hR.2.1] at h
    exact (Sum.inr.inj h).symm
  · have h1 := hR.2.2 v hv
    have h2 : MarkedGraphOfGroups.flip (b0 v) = b0 v := by rw [h]; rfl
    change ht (G.vx (MarkedGraphOfGroups.flip (b0 v))) < ht v at h1
    rw [h2, hR.1] at h1
    exact absurd h1 (lt_irrefl _)

theorem b0_inj (hR : Root G j0 b0 ht) {v w : Fin (G.r + 1)} (h : flagEdgeOrLeg (b0 v) = flagEdgeOrLeg (b0 w)) : v = w := by
  have key : ∀ v w : Fin (G.r + 1), b0 w = b0 v → v = w := fun v w h => by rw [← hR.1 v, ← h, hR.1]
  rcases flag_eq_or_eq_flip_of_edge_eq h with h1 | h1
  · exact key _ _ h1
  have h2 : b0 v = MarkedGraphOfGroups.flip (b0 w) := by rw [h1, flag_flip_flip]
  by_cases hv : v = G.vx (Sum.inr j0)
  · exact key _ _ (by rw [h1, hv, hR.2.1]; rfl)
  by_cases hw : w = G.vx (Sum.inr j0)
  · exact (key _ _ (by rw [h2, hw, hR.2.1]; rfl)).symm
  have a1 : ht (G.vx (MarkedGraphOfGroups.flip (b0 v))) < ht v := hR.2.2 v hv
  have a2 : ht (G.vx (MarkedGraphOfGroups.flip (b0 w))) < ht w := hR.2.2 w hw
  rw [← h1, hR.1] at a1
  rw [← h2, hR.1] at a2
  omega

theorem free_ne (hR : Root G j0 b0 ht) {b : GraphFlag k n} (hb : Free G j0 b0 b) (v : Fin (G.r + 1)) :
    flagEdgeOrLeg b ≠ flagEdgeOrLeg (b0 v) := by
  intro h
  rcases hb with ⟨j, hj, rfl⟩ | ⟨e, he, rfl⟩
  · rcases flag_eq_or_eq_flip_of_edge_eq h with h1 | h1
    · exact hj (leg_eq_rootLeg_of_parentFlag_eq hR h1)
    · exact hj (leg_eq_rootLeg_of_parentFlag_eq hR h1)
  · rcases flag_eq_or_eq_flip_of_edge_eq h with h1 | h1
    · exact he ⟨v, _, h1⟩
    · exact he ⟨v, _, h1⟩

theorem free_card (hR : Root G j0 b0 ht) : Nat.card {b : GraphFlag k n // Free G j0 b0 b} + (G.r + 1) ≤ k + n := by
  let f : {b : GraphFlag k n // Free G j0 b0 b} ⊕ Fin (G.r + 1) → Fin k ⊕ Fin n :=
    Sum.elim (fun b => flagEdgeOrLeg b.1) (fun v => flagEdgeOrLeg (b0 v))
  have hf : Function.Injective f := by
    rintro (⟨b, hb⟩ | v) (⟨b', hb'⟩ | w) h
    · have h' : flagEdgeOrLeg b = flagEdgeOrLeg b' := h
      have : b = b' := by
        rcases hb with ⟨j, _, rfl⟩ | ⟨e, _, rfl⟩ <;> rcases hb' with ⟨j', _, rfl⟩ | ⟨e', _, rfl⟩ <;>
          simp only [flagEdgeOrLeg] at h' <;> cases h' <;> rfl
      subst this
      rfl
    · exact absurd h (free_ne hR hb w)
    · exact absurd (Eq.symm h) (free_ne hR hb' v)
    · exact congrArg Sum.inr (b0_inj hR h)
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_sum] using this

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
