import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AbstractCalculus

noncomputable section

namespace PadicSections
namespace G
namespace HR

def FrobeniusPointData.HasPeriodicPoints (A : FrobeniusPointData) : Prop := A.Hyp ∧ ∀ i (y : A.Pt i), ∃ d ∈ A.Dg i, A.fr i d y = y

def EffLe {M : Type} [Monoid M] (e : MonoidAlgebra ℤ M) (B : ℕ) : Prop :=
  e ≠ 0 ∧ (∀ y, 0 ≤ e.coeff y) ∧ (e.coeff.sum fun _ m => m) ≤ (B : ℤ)

def ACalc2 (PP : ValuationSubring Qb) (A : FrobeniusPointData) (r₁ : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)) : Prop :=
  (∀ r, ∀ e ∈ RR r, (∀ i, (fun x => groupRingLambdaCoeff i (e x)) ∈ RR r) ∧
    (∀ x ∈ AXs A r, ∀ y ∈ (e x).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ x ∈ AXs A r, ∀ j, 1 ≤ j → e ⟨x.1, x.2.1 * j, x.2.2⟩ = groupRingPowerMap j (e x)) ∧
    ∃ N, 1 ≤ N ∧ ∀ x ∈ AXs A r, groupRingSumHom (e x) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}) ∧
  (∀ r, ∀ e ∈ RR r, ∀ x ∈ AXs A r, ∀ d₀, d₀ ∈ A.Dg x.1 → d₀ ∣ x.2.1 →
    e ⟨x.1, x.2.1, fun j => A.fr x.1 d₀ (x.2.2 j)⟩ = e x) ∧
  (∀ r, ∀ e ∈ RR r, (fun x : PointTupleWithDegree A (r + 1) => e ⟨x.1, x.2.1, Fin.init x.2.2⟩) ∈ RR (r + 1)) ∧
  (∀ r, ∀ e ∈ RR (r + 1), ∃ e' ∈ RR r, ∀ x ∈ AXs A r,
    groupRingSumHom (e' x) = ∑ᶠ y ∈ NewFrobeniusFixedPoints A x x.2.1, groupRingSumHom (e ⟨x.1, x.2.1, Fin.snoc x.2.2 y⟩)) ∧
  ∀ r, r₁ ≤ r → ∃ B' : ℕ, ∃ w ∈ RR (r + 1), ∃ w' ∈ RR r,
    (∀ x ∈ AXs A r, groupRingSumHom (w' x) = ∑ᶠ y ∈ NewFrobeniusFixedPoints A x x.2.1, groupRingSumHom (w ⟨x.1, x.2.1, Fin.snoc x.2.2 y⟩)) ∧
    (∀ x ∈ AXs A (r + 1), EffLe (uMap PP (w x)) B') ∧
    ∀ x ∈ AXs A r, ∃ e, uMap PP (w' x) = -e ∧ EffLe e B'

end HR
end G
end PadicSections
