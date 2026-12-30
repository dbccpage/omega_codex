import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsPBasisExpansion (p : ℕ) (t f : F) (u : Fin p → F) : Prop := f = ∑ s, u s ^ p * t ^ (s : ℕ)

def ExistsUniquePBasisCoords : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], IsFunField k F → ∀ t : F, dd (k := k) t ≠ 0 → ∀ f : F, ∃! u : Fin p → F, IsPBasisExpansion p t f u

def DifferentialJetCriterion : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → IsFunField k F → ∀ (t : F) (z : HPlace k F) (c : k), z.deg = 1 →
    IsUnif z (t - algebraMap k F c) → ∀ (f : F) (u : Fin p → F), IsPBasisExpansion p t f u →
    (∀ s, z.1.valuation (u s) ≤ 1) →
      (HOrdGe z (p : ℤ) (dd (k := k) f) ↔ ∀ s : Fin p, (s : ℕ) ≠ 0 → z.1.valuation (u s) < 1)

def ExistsSeparatingUniformizer : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∃ t : F, dd (k := k) t ≠ 0 ∧
      ∀ V, B V ≠ 0 → ∃ c : k, IsUnif V (t - algebraMap k F c)

def ExistsJetPoints : Prop :=
  JacobsonLogDerivFormula → NilpotentIdealPowerVanishes → WiebeDetNeZero →
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    (∀ V, B V ≠ 0 → ∃ c : k, IsUnif V (t - algebraMap k F c)) →
    ∃ z : Fin g → HPlace k F, Function.Injective z ∧
      (∀ j, (z j).deg = 1 ∧ B (z j) = 0 ∧ ∃ c : k, IsUnif (z j) (t - algebraMap k F c)) ∧
      ∀ f ∈ LSp ((p : ℤ) • B), ∀ u : Fin p → F, IsPBasisExpansion p t f u →
        (∀ s j, (z j).1.valuation (u s) ≤ 1) ∧
        ((∀ j, ∀ s : Fin p, (s : ℕ) ≠ 0 → (z j).1.valuation (u s) < 1) →
          ∃ c : k, f = algebraMap k F c)

structure HCoreLeaves : Prop where
  pb : ExistsUniquePBasisCoords
  jet : DifferentialJetCriterion
  tt : ExistsSeparatingUniformizer
  pts : ExistsJetPoints

theorem hCore_of_leaves (h : HCoreLeaves) : ExistsPointsOfNonspecial := by
  intro hJ hN hW k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB
  obtain ⟨t, ht, htB⟩ := h.tt k F p hp2 g hF hg hg1 B hB
  obtain ⟨z, hz, hzB, hzf⟩ := h.pts hJ hN hW k F p hp2 g hF hg hg1 B hB t ht htB
  refine ⟨z, hz, fun j => ⟨(hzB j).1, (hzB j).2.1⟩, ?_⟩
  intro f hf hord
  obtain ⟨u, hu, -⟩ := h.pb k F p hF t ht f
  obtain ⟨hreg, hconst⟩ := hzf f hf u hu
  obtain ⟨c, rfl⟩ := hconst fun j s hs => by
    obtain ⟨cj, hcj⟩ := (hzB j).2.2
    exact (h.jet k F p hp2 hF t (z j) cj (hzB j).1 hcj _ u hu (fun s => hreg s j)).1 (hord j) s hs
  simp [dd]

end G
end PadicSections

end
