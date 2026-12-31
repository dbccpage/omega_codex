import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
noncomputable section

def joinedToRootByLength {V B : Type} (vx : B → V) (fl : B → B) (o : V) : ℕ → V → Prop
  | 0, v => v = o
  | m + 1, v => ∃ b : B, vx b = v ∧ joinedToRootByLength vx fl o m (vx (fl b))

theorem rootedMaximalTree_statement (p : ℕ) [Fact p.Prime] : Tree_Cut p := by
  intro F _ _ _ _ _ _ k n G j0 hC
  classical
  have hall : ∀ v, ∃ m, joinedToRootByLength G.vx MarkedGraphOfGroups.flip (G.vx (Sum.inr j0)) m v := by
    intro v
    have hS : ∀ e : Fin k, (∃ m, joinedToRootByLength G.vx MarkedGraphOfGroups.flip (G.vx (Sum.inr j0)) m (G.vo e)) ↔
        ∃ m, joinedToRootByLength G.vx MarkedGraphOfGroups.flip (G.vx (Sum.inr j0)) m (G.vt e) := fun e =>
      ⟨fun ⟨m, h⟩ => ⟨m + 1, Sum.inl (e, true), rfl, h⟩, fun ⟨m, h⟩ => ⟨m + 1, Sum.inl (e, false), rfl, h⟩⟩
    have := hC (fun v _ => if ∃ m, joinedToRootByLength G.vx MarkedGraphOfGroups.flip (G.vx (Sum.inr j0)) m v then (1 : ZMod p) else 0)
      (fun v => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun e f => by simp only [hS e])
      v (G.vx (Sum.inr j0)) 1 1
    have h0 : ∃ m, joinedToRootByLength G.vx MarkedGraphOfGroups.flip (G.vx (Sum.inr j0)) m (G.vx (Sum.inr j0)) := ⟨0, rfl⟩
    simp only [h0, if_true] at this
    by_contra hne
    rw [if_neg hne] at this
    exact zero_ne_one this
  have hb : ∀ v, ∃ b : GraphFlag k n, G.vx b = v ∧ (v = G.vx (Sum.inr j0) → b = Sum.inr j0) ∧
      (v ≠ G.vx (Sum.inr j0) → Nat.find (hall (G.vx (MarkedGraphOfGroups.flip b))) < Nat.find (hall v)) := by
    intro v
    by_cases hv : v = G.vx (Sum.inr j0)
    · exact ⟨Sum.inr j0, hv.symm, fun _ => rfl, fun h => absurd hv h⟩
    · have h := Nat.find_spec (hall v)
      generalize Nat.find (hall v) = m at h
      cases m with
      | zero => exact absurd h hv
      | succ m =>
        obtain ⟨b, hb, hm⟩ := h
        exact ⟨b, hb, fun h => absurd h hv, fun _ => Nat.lt_succ_of_le (Nat.find_min' _ hm)⟩
  choose b0 h1 h2 h3 using hb
  exact ⟨b0, fun v => Nat.find (hall v), h1, h2 _ rfl, h3⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount
