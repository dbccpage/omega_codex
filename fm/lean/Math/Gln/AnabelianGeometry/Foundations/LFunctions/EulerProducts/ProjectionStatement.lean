import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeightedAbstractCalculus

noncomputable section

namespace PadicSections
namespace G
namespace SmallFibreProjection

open HR

def rk {M : Type} [Monoid M] (e : MonoidAlgebra ℤ M) : ℤ := e.coeff.sum fun _ m => m

open Classical in
def R5h (PP : ValuationSubring Qb) (A : FrobeniusPointData) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)) : Prop :=
  ∀ r, ∀ e ∈ RR r, ∀ ρh : ℕ, (∀ x ∈ AXs A r, (∀ y, 0 ≤ (uMap PP (e x)).coeff y) ∧
      rk (uMap PP (e x)) ≤ ρh) →
    ∀ i : ℤ, ∃ e'' ∈ RR r, ∀ x ∈ AXs A r,
      uMap PP (e'' x) = if rk (uMap PP (e x)) = i then 1 else 0

open Classical in
def Stmt : Prop :=
  ∀ (PP : ValuationSubring Qb) (p : ℕ), PP.valuation (p : Qb) < 1 →
    ∀ (A : FrobeniusPointData) (r₁ : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)),
    A.HasPeriodicPoints → ACalc2 PP A r₁ RR → R5h PP A RR →
    ∀ r, r₁ ≤ r → ∀ (Z : (i : A.I) → (Fin (r + 1) → A.Pt i) → Prop),
    ∀ e ∈ RR (r + 1), (∀ x ∈ AXs A (r + 1), uMap PP (e x) = if Z x.1 x.2.2 then 1 else 0) →
    ∀ B : ℕ, (∀ (i : A.I) (P : Fin r → A.Pt i), Function.Injective P →
        ({y | y ∉ Set.range P ∧ Z i (Fin.snoc P y)}.Finite ∧
          {y | y ∉ Set.range P ∧ Z i (Fin.snoc P y)}.ncard ≤ B) ∨
        ({y | y ∉ Set.range P ∧ ¬ Z i (Fin.snoc P y)}.Finite ∧
          {y | y ∉ Set.range P ∧ ¬ Z i (Fin.snoc P y)}.ncard ≤ B)) →
    ∃ e' ∈ RR r, ∀ x ∈ AXs A r,
      uMap PP (e' x) = if (∃ y, y ∉ Set.range x.2.2 ∧ Z x.1 (Fin.snoc x.2.2 y)) then 1 else 0

end SmallFibreProjection
end G
end PadicSections
