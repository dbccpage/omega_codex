import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.LocalData
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HValAt (V : HPlace k F) (f : F) (c : k) : Prop :=
  V.1.valuation (f - algebraMap k F c) < 1

def HCoord (p g : ℕ) (t : F) (b : Fin g → HPlace k F) (c : Fin g → k)
    (gb : Fin g × Fin (p - 1) → F) (u : Fin g × Fin (p - 1) → Fin p → F)
    (ah : Fin g × Fin (p - 1) → Fin g → Fin (p - 1) → ℕ → k) : Prop :=
  (∀ r, IsPBasisExpansion p t (gb r) (u r)) ∧
    ∀ r j s, IsSer (b j) (t - algebraMap k F (c j))
      ((t - algebraMap k F (c j)) * u r (FinPredSucc s)) (ah r j s)

def ExistsCoordsAndExpansions : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a → ∃ u ah, HCoord p g t b c gb u ah

def TwistedDetNeZero : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a → ∀ u ah, HCoord p g t b c gb u ah →
      (Matrix.of fun (r js : Fin g × Fin (p - 1)) =>
        HPsEnt p js.1 ((js.2 : ℕ) + 1) (a r js.1)).det ≠ 0 →
      (Matrix.of fun (r js : Fin g × Fin (p - 1)) =>
        HPsEnt 1 js.1 0 (ah r js.1 js.2)).det ≠ 0

def EvaluatedDetNeZero : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a → ∀ u ah, HCoord p g t b c gb u ah →
      (Matrix.of fun (r js : Fin g × Fin (p - 1)) =>
        HPsEnt 1 js.1 0 (ah r js.1 js.2)).det ≠ 0 →
    ∃ (z : Fin g → HPlace k F) (val : Fin g × Fin (p - 1) → Fin g → Fin p → k),
      Function.Injective z ∧
      (∀ j, (z j).deg = 1 ∧ B (z j) = 0 ∧ ∃ c : k, IsUnif (z j) (t - algebraMap k F c)) ∧
      (∀ r j s, (z j).1.valuation (u r s) ≤ 1 ∧ HValAt (z j) (u r s) (val r j s)) ∧
      (Matrix.of fun (r js : Fin g × Fin (p - 1)) => val r js.1 (FinPredSucc js.2)).det ≠ 0

def PointsOfEvaluatedDet : Prop :=
  ExistsUniquePBasisCoords →
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p], p ≠ 2 → ∀ g : ℕ, IsFunField k F → IsGenus k F (g : ℤ) → 1 ≤ g →
    ∀ B : HDiv k F, IsReducedNonspecial g B → ∀ t : F, dd (k := k) t ≠ 0 →
    ∀ b c gb a, NonspecialDivisorLocalData p g B t b c gb a → ∀ u ah, HCoord p g t b c gb u ah →
    ∀ (z : Fin g → HPlace k F) (val : Fin g × Fin (p - 1) → Fin g → Fin p → k),
      (∀ j, (z j).deg = 1 ∧ B (z j) = 0) →
      (∀ r j s, (z j).1.valuation (u r s) ≤ 1 ∧ HValAt (z j) (u r s) (val r j s)) →
      (Matrix.of fun (r js : Fin g × Fin (p - 1)) => val r js.1 (FinPredSucc js.2)).det ≠ 0 →
      ∀ f ∈ LSp ((p : ℤ) • B), ∀ w : Fin p → F, IsPBasisExpansion p t f w →
        (∀ s j, (z j).1.valuation (w s) ≤ 1) ∧
        ((∀ j, ∀ s : Fin p, (s : ℕ) ≠ 0 → (z j).1.valuation (w s) < 1) →
          ∃ c : k, f = algebraMap k F c)

theorem pointsOfThetaNeZero_of_det_ne_zero (hpb : ExistsUniquePBasisCoords) (hu : ExistsCoordsAndExpansions) (htw : TwistedDetNeZero) (hev : EvaluatedDetNeZero)
    (has : PointsOfEvaluatedDet) : PointsOfThetaNeZero := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD hth
  obtain ⟨u, ah, hc⟩ := hu k F p hp2 g hF hg hg1 B hB t htd b c gb a hD
  obtain ⟨z, val, hz, hzB, hzu, hdet⟩ := hev k F p hp2 g hF hg hg1 B hB t htd b c gb a hD u ah hc
    (htw k F p hp2 g hF hg hg1 B hB t htd b c gb a hD u ah hc hth)
  exact ⟨z, hz, hzB, has hpb k F p hp2 g hF hg hg1 B hB t htd b c gb a hD u ah hc z val
    (fun j => ⟨(hzB j).1, (hzB j).2.1⟩) hzu hdet⟩

end G
end PadicSections

end
