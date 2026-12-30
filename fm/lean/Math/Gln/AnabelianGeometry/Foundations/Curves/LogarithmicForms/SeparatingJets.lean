import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.PBasisJets

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

def SeparatingJetCriterion : Prop :=
  ExistsUniquePBasisCoords →
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → IsFunField k F → ∀ (t : F) (z : HPlace k F) (c : k), z.deg = 1 →
    dd (k := k) t ≠ 0 → IsUnif z (t - algebraMap k F c) → ∀ (f : F) (u : Fin p → F),
    IsPBasisExpansion p t f u → (∀ s, z.1.valuation (u s) ≤ 1) →
      (HOrdGe z (p : ℤ) (dd (k := k) f) ↔ ∀ s : Fin p, (s : ℕ) ≠ 0 → z.1.valuation (u s) < 1)

theorem hCore_of_leaves2 (hpb : ExistsUniquePBasisCoords) (hjet : SeparatingJetCriterion) (htt : ExistsSeparatingUniformizer) (hpts : ExistsJetPoints) :
    ExistsPointsOfNonspecial := by
  intro hJ hN hW k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB
  obtain ⟨t, ht, htB⟩ := htt k F p hp2 g hF hg hg1 B hB
  obtain ⟨z, hz, hzB, hzf⟩ := hpts hJ hN hW k F p hp2 g hF hg hg1 B hB t ht htB
  refine ⟨z, hz, fun j => ⟨(hzB j).1, (hzB j).2.1⟩, ?_⟩
  intro f hf hord
  obtain ⟨u, hu, -⟩ := hpb k F p hF t ht f
  obtain ⟨hreg, hconst⟩ := hzf f hf u hu
  obtain ⟨c, rfl⟩ := hconst fun j s hs => by
    obtain ⟨cj, hcj⟩ := (hzB j).2.2
    exact (hjet hpb k F p hp2 hF t (z j) cj (hzB j).1 ht hcj _ u hu (fun s => hreg s j)).1
      (hord j) s hs
  simp [dd]

end G
end PadicSections

end
