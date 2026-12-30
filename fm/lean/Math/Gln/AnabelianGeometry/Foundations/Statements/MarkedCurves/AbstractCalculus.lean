import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace HR

structure FrobeniusPointData where
  I : Type
  Pt : I → Type
  Dg : I → Set ℕ
  fr : (i : I) → ℕ → Equiv.Perm (Pt i)

abbrev PointTupleWithDegree (A : FrobeniusPointData) (r : ℕ) : Type := (i : A.I) × ℕ × (Fin r → A.Pt i)

def FrobeniusPointData.Hyp (A : FrobeniusPointData) : Prop :=
  (∀ i d, d ∈ A.Dg i → 1 ≤ d) ∧ (∀ i d j, d ∈ A.Dg i → 1 ≤ j → d * j ∈ A.Dg i) ∧
  (∀ i d j, d ∈ A.Dg i → 1 ≤ j → A.fr i (d * j) = A.fr i d ^ j) ∧ ∀ i d, d ∈ A.Dg i → {y | A.fr i d y = y}.Finite

def AXs (A : FrobeniusPointData) (r : ℕ) : Set (PointTupleWithDegree A r) :=
  {x | x.2.1 ∈ A.Dg x.1 ∧ Function.Injective x.2.2 ∧ ∀ j, A.fr x.1 x.2.1 (x.2.2 j) = x.2.2 j}

def NewFrobeniusFixedPoints (A : FrobeniusPointData) {r : ℕ} (x : PointTupleWithDegree A r) (d' : ℕ) : Set (A.Pt x.1) :=
  {y | A.fr x.1 d' y = y ∧ y ∉ Set.range x.2.2}

def AbstractPointCalculus (PP : ValuationSubring Qb) (A : FrobeniusPointData) (n : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)) : Prop :=
  (∀ r, ∀ e ∈ RR r, (∀ i, (fun x => groupRingLambdaCoeff i (e x)) ∈ RR r) ∧
    (∀ x ∈ AXs A r, ∀ y ∈ (e x).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ x ∈ AXs A r, ∀ j, 1 ≤ j → e ⟨x.1, x.2.1 * j, x.2.2⟩ = groupRingPowerMap j (e x)) ∧
    ∃ N, 1 ≤ N ∧ ∀ x ∈ AXs A r, groupRingSumHom (e x) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}) ∧
  (∀ r, ∀ e ∈ RR r, ∀ x ∈ AXs A r, ∀ d₀, d₀ ∈ A.Dg x.1 → d₀ ∣ x.2.1 →
    e ⟨x.1, x.2.1, fun j => A.fr x.1 d₀ (x.2.2 j)⟩ = e x) ∧
  (∀ r, ∀ e ∈ RR r, (fun x : PointTupleWithDegree A (r + 1) => e ⟨x.1, x.2.1, Fin.init x.2.2⟩) ∈ RR (r + 1)) ∧
  (∀ r, ∀ e ∈ RR (r + 1), ∃ e' ∈ RR r, ∀ x ∈ AXs A r,
    groupRingSumHom (e' x) = ∑ᶠ y ∈ NewFrobeniusFixedPoints A x x.2.1, groupRingSumHom (e ⟨x.1, x.2.1, Fin.snoc x.2.2 y⟩)) ∧
  ∃ B : ℕ → ℕ, ∀ r, 2 - n ≤ r → ∀ x ∈ AXs A r, ∃ z : UnitsGroupRing₂, (∀ y ∈ z.coeff.support, (y : Qb) ∈ PP) ∧
    (∀ j, 1 ≤ j → groupRingSumHom (groupRingPowerMap j z) = ((NewFrobeniusFixedPoints A x (x.2.1 * j)).ncard : Qb)) ∧
    ∃ e : MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ, uMap PP z = -e ∧ e ≠ 0 ∧
      (∀ y, 0 ≤ e.coeff y) ∧ (e.coeff.sum fun _ m => m) ≤ (B r : ℤ)

end HR
end G
end PadicSections
