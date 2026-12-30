import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.PBasisJets

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HPsEnt {g : ℕ} (p : ℕ) (j : Fin g) (s : ℕ) (a : ℕ → k) : MvPowerSeries (Fin g) k :=
  fun m => if m = Finsupp.single j (m j) then a (p * m j + s) else 0

def NonspecialDivisorLocalData (p g : ℕ) (B : HDiv k F) (t : F) (b : Fin g → HPlace k F) (c : Fin g → k)
    (gb : Fin g × Fin (p - 1) → F) (a : Fin g × Fin (p - 1) → Fin g → ℕ → k) : Prop :=
  Function.Injective b ∧ B = DivisorOfPlaces b ∧ (∀ j, IsUnif (b j) (t - algebraMap k F (c j))) ∧
    (∀ r, gb r ∈ LSp ((p : ℤ) • B)) ∧
    (∀ f ∈ LSp ((p : ℤ) • B), ∃ c0 : k, ∃ μ : Fin g × Fin (p - 1) → k,
      f = algebraMap k F c0 + ∑ r, μ r • gb r) ∧
    (∀ (μ : Fin g × Fin (p - 1) → k) (c0 : k), ∑ r, μ r • gb r = algebraMap k F c0 → μ = 0) ∧
    ∀ r j, IsSer (b j) (t - algebraMap k F (c j)) ((t - algebraMap k F (c j)) ^ p * gb r) (a r j)

def ExistsExpansionData : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    (∀ V, B V ≠ 0 → ∃ c : k, IsUnif V (t - algebraMap k F c)) →
    ∃ b c gb a, NonspecialDivisorLocalData p g B t b c gb a

def ThetaDetNeZero : Prop :=
  JacobsonLogDerivFormula → NilpotentIdealPowerVanishes → WiebeDetNeZero →
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a →
      (Matrix.of fun (r js : Fin g × Fin (p - 1)) =>
        HPsEnt p js.1 ((js.2 : ℕ) + 1) (a r js.1)).det ≠ 0

def PointsOfThetaNeZero : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a →
      (Matrix.of fun (r js : Fin g × Fin (p - 1)) =>
        HPsEnt p js.1 ((js.2 : ℕ) + 1) (a r js.1)).det ≠ 0 →
    ∃ z : Fin g → HPlace k F, Function.Injective z ∧
      (∀ j, (z j).deg = 1 ∧ B (z j) = 0 ∧ ∃ c : k, IsUnif (z j) (t - algebraMap k F c)) ∧
      ∀ f ∈ LSp ((p : ℤ) • B), ∀ u : Fin p → F, IsPBasisExpansion p t f u →
        (∀ s j, (z j).1.valuation (u s) ≤ 1) ∧
        ((∀ j, ∀ s : Fin p, (s : ℕ) ≠ 0 → (z j).1.valuation (u s) < 1) →
          ∃ c : k, f = algebraMap k F c)

theorem hPts_of_leaves (hd : ExistsExpansionData) (ht : ThetaDetNeZero) (hv : PointsOfThetaNeZero) : ExistsJetPoints := by
  intro hJ hN hW k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd htB
  obtain ⟨b, c, gb, a, h⟩ := hd k F p hp2 g hF hg hg1 B hB t htd htB
  exact hv k F p hp2 g hF hg hg1 B hB t htd b c gb a h
    (ht hJ hN hW k F p hp2 g hF hg hg1 B hB t htd b c gb a h)

end G
end PadicSections

end
