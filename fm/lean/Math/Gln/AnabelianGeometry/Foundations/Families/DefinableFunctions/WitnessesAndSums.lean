import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.ValuesAtPlaces

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

def AdmittedWitnessExists : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
  ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), C.g = g → IsCurveFamily p l n π c PL C Gla ze →
  ∀ m b, 1 ≤ m → 1 ≤ b → ∀ s ∈ PL, ∃ w : FrobeniusWitness C PL Gla m b, w.s = s

def AdmissibleFunctionsRingFixedSum : Prop := ∀ (A : FrobeniusPointData) (n : ℕ) (PP : ValuationSubring Qb) (r₁ : ℕ)
  (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)), A.HasPeriodicPoints → ACalc2 PP A r₁ RR →
  (∀ e : PointWithPlaces A n 0 0 → UnitsGroupRing₂, e ∈ AdmissibleFunctionsWithPlaces A n RR 0 0 ↔ ∃ e' ∈ RR 0, ∀ t : PointWithPlaces A n 0 0, t.1 ∈ AXs A 0 → e t = e' t.1) ∧
  (∀ N r, (1 : PointWithPlaces A n r N → UnitsGroupRing₂) ∈ AdmissibleFunctionsWithPlaces A n RR N r ∧ ∀ e ∈ AdmissibleFunctionsWithPlaces A n RR N r, ∀ f ∈ AdmissibleFunctionsWithPlaces A n RR N r,
    (e + f) ∈ AdmissibleFunctionsWithPlaces A n RR N r ∧ (e * f) ∈ AdmissibleFunctionsWithPlaces A n RR N r ∧ (-e) ∈ AdmissibleFunctionsWithPlaces A n RR N r) ∧
  (∀ N r, ∀ e ∈ AdmissibleFunctionsWithPlaces A n RR N r, (∀ t ∈ FixedPointsWithPlaces A n r N, ∀ y ∈ (e t).coeff.support, (y : Qb) ∈ PP) ∧
    (∀ t ∈ FixedPointsWithPlaces A n r N, ∀ j, 1 ≤ j → e ⟨⟨t.1.1, t.1.2.1 * j, t.1.2.2⟩, t.2⟩ = groupRingPowerMap j (e t)) ∧
    ∃ N', 1 ≤ N' ∧ ∀ t ∈ FixedPointsWithPlaces A n r N, groupRingSumHom (e t) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N' = 1}) ∧
  ∀ (N k : ℕ), ∀ e ∈ AdmissibleFunctionsWithPlaces A n RR (N + k) 0, ∃ e' ∈ AdmissibleFunctionsWithPlaces A n RR N 0, ∀ t ∈ FixedPointsWithPlaces A n 0 N,
    groupRingSumHom (e' t) = ∑ᶠ y ∈ Function.fixedPoints ⇑(phA A n k t), groupRingSumHom (e (extA A n t 1 y))

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}
  (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K))) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)

def muDivX {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 N) (μ : Fin N → ℤ) : HDiv (kF (K := K) p) (C.L t.1.1.s) :=
  ∑ j, Finsupp.single (furtherPlacesOnCurve C PL Gla m b t j) (μ j)

def X4 (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)) : Prop :=
  ∀ (N : ℕ) (μ : Fin N → ℤ) (x₀ x₁ : Fin N) (om : Qbˣ), IsPrimitiveRoot om (l ^ b) →
  ∃ e ∈ AdmissibleFunctionsWithPlaces (CurveFamilyPointData C PL Gla m b) n RR N 0, ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 N,
    muDivX C PL Gla m b t μ (furtherPlacesOnCurve C PL Gla m b t x₀) = 0 → muDivX C PL Gla m b t μ (furtherPlacesOnCurve C PL Gla m b t x₁) = 0 →
    (∀ (f : C.L t.1.1.s) (c₀ c₁ : kF (K := K) p), f ≠ 0 → IsDivOf (kF (K := K) p) (C.L t.1.1.s) f (muDivX C PL Gla m b t μ) →
      c₁ ≠ 0 → (furtherPlacesOnCurve C PL Gla m b t x₀).1.valuation (f - algebraMap _ _ c₀) < 1 →
      (furtherPlacesOnCurve C PL Gla m b t x₁).1.valuation (f - algebraMap _ _ c₁) < 1 →
      ∀ i : ℕ, (c₀ / c₁) ^ ((p ^ t.1.2.1 - 1) / l ^ b) = ze b t.1.1.s ^ i →
        uMap PP (e t) = uMap PP (MonoidAlgebra.single (om ^ i) 1)) ∧
    ((¬ ∃ f : C.L t.1.1.s, f ≠ 0 ∧ IsDivOf (kF (K := K) p) (C.L t.1.1.s) f (muDivX C PL Gla m b t μ)) →
      uMap PP (e t) = 0)

def LabelledPlaceSumAtLevel : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)
  (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)),
  GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces C PL ze m b) → (∀ s ∈ PL, Function.Injective (C.S s)) →
  ∀ r₁, BaseFamilyCalculus p l n PP C PL Gla (smG C PL Gla ze) r₁ m b RR → A7G p l n PP C PL Gla ze m b RR →
    X4 C PL Gla ze m b PP RR

def DefinableOfWitnessOverEachPlace : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)
  (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)),
  PP.valuation (p : Qb) < 1 → GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces C PL ze m b) → PlaceFunctionDefinability →
  (∀ s ∈ PL, ∃ w : FrobeniusWitness C PL Gla m b, w.s = s) →
  BaseFamilyCalculus p l n PP C PL Gla (smG C PL Gla ze) 0 m b RR → DefinableZeroSetsInRing C PL Gla ze m b PP RR

end HR
end G
end PadicSections
