import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PositiveGenusReduction
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.AbstractPoints
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableZeros
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame


variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}
  (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K))) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)

def plH (w : FrobeniusWitness C PL Gla m b) : CuspOrPoint (CurveFamilyPointData C PL Gla m b) n w → HPlace (kF (K := K) p) (C.L w.s) :=
  Sum.elim (C.S w.s) fun V => ⟨V.1, V.2.2.1, V.2.1⟩

def tsub {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 N) : {s // s ∈ PL} := ⟨t.1.1.s, t.1.1.hs⟩

def furtherPlacesOnCurve {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 N) : Fin N → HPlace (kF (K := K) p) (C.L t.1.1.s) :=
  fun j => plH C PL Gla m b t.1.1 (t.2 j)

def objectShapePlaces {F : Fam} {N r : ℕ} (o : MarkedFamilyMember F) (h : o.s = r) (sh : Fin N → Fin F.n ⊕ Fin r) :
    Fin N → HPlace F.k (F.L o.i) :=
  fun j => Sum.elim (F.S o.i) (fun a => o.P (Fin.cast h.symm a)) (sh j)

def DXf (N : ℕ) : Set ((s : {s // s ∈ PL}) → (Fin N → HPlace (kF (K := K) p) (C.L s.1)) → kF (K := K) p) :=
  {ta | ∀ (r : ℕ) (sh : Fin N → Fin n ⊕ Fin r),
    (fun o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b) => if h : o.s = r then ta o.i (objectShapePlaces o h sh) else 0) ∈ definableFunctionRing (TypeFamilyOnPlaces C PL ze m b) r}

def LXf (N : ℕ) : Set ((s : {s // s ∈ PL}) → (Fin N → HPlace (kF (K := K) p) (C.L s.1)) → C.L s.1) :=
  {f | ∀ (r : ℕ) (sh : Fin N → Fin n ⊕ Fin r),
    (fun o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b) => if h : o.s = r then f o.i (objectShapePlaces o h sh) else 0 :
      (o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b)) → (TypeFamilyOnPlaces C PL ze m b).L o.i) ∈ dfFn (TypeFamilyOnPlaces C PL ze m b) r}

variable (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)) (r₀ : ℕ)
  (AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))))

def SupportedFixedPointFunctions (N : ℕ) : Set (PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N) → UnitsGroupRing₂) :=
  {φ | (∀ t, ∀ y ∈ (φ t).coeff.support, (y : Qb) ∈ PP) ∧ ∃ e ∈ AdmissibleFunctionsWithPlaces (CurveFamilyPointData C PL Gla m b) n RR (r₀ + N) 0,
    ∀ᶠ o in AF, ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N),
      (⟨tsub C PL Gla m b t, fun j => furtherPlacesOnCurve C PL Gla m b t (Fin.castAdd N j)⟩ :
        (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) = o →
      uMap PP (φ t) = uMap PP (e t)}

def teichmullerBracket {N : ℕ} (io : ValuationSubring (HE.Cl K) → kF (K := K) p →+* IsLocalRing.ResidueField PP)
    (te : (IsLocalRing.ResidueField PP)ˣ → Qbˣ) (q' : ℕ)
    (be : (s : {s // s ∈ PL}) → (Fin N → HPlace (kF (K := K) p) (C.L s.1)) → kF (K := K) p)
    (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 N) : UnitsGroupRing₂ :=
  open Classical in
  if h : io t.1.1.s (be (tsub C PL Gla m b t) (furtherPlacesOnCurve C PL Gla m b t) ^ ((p ^ t.1.2.1 - 1) / q')) ≠ 0 then
    MonoidAlgebra.single (te (Units.mk0 _ h)) 1 else 0

def forgetX {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + (N + 1))) : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N) :=
  ⟨t.1, fun j => t.2 (Fin.castSucc j)⟩

def X1 : Prop := ∀ N : ℕ,
  (∀ φ ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N, ∀ ψ ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N,
    (φ + ψ) ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N ∧ (φ * ψ) ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N) ∧
  (∀ φ ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N, (-φ) ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N) ∧
  (1 : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N) → UnitsGroupRing₂) ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N ∧
  (∀ φ ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N, ∀ i : ℕ, (fun t => groupRingLambdaCoeff i (φ t)) ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N) ∧
  ∀ φ ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N,
    (fun t => φ (forgetX C PL Gla m b r₀ t)) ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF (N + 1)

open Classical in
def X2 : Prop := ∀ N : ℕ, ∀ ta ∈ DXf C PL ze m b (r₀ + N),
  (fun t => if ta (tsub C PL Gla m b t) (furtherPlacesOnCurve C PL Gla m b t) = 0 then (1 : UnitsGroupRing₂) else 0) ∈
    SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N

def extendPointByPlaces {N k : ℕ} (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N)) (j : ℕ) (y : Fin k → CuspOrPoint (CurveFamilyPointData C PL Gla m b) n t.1.1) :
    PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + (N + k)) :=
  ⟨(extA (CurveFamilyPointData C PL Gla m b) n t j y).1,
    fun i => (extA (CurveFamilyPointData C PL Gla m b) n t j y).2 (Fin.cast (Nat.add_assoc r₀ N k).symm i)⟩

def X3 : Prop := ∀ (N k : ℕ) (Nu : Type) [Fintype Nu] (φ : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + (N + k)) → UnitsGroupRing₂),
  φ ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF (N + k) →
  ∀ (w : (t : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N)) → Nu → (Fin k → CuspOrPoint (CurveFamilyPointData C PL Gla m b) n t.1.1) →
      IsLocalRing.ResidueField PP)
    (ps : PointWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N) → UnitsGroupRing₂), (∀ t, ∀ y ∈ (ps t).coeff.support, (y : Qb) ∈ PP) →
  (∀ᶠ o in AF, ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 (r₀ + N),
    (⟨tsub C PL Gla m b t, fun j => furtherPlacesOnCurve C PL Gla m b t (Fin.castAdd N j)⟩ :
      (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) = o →
    (∀ j : ℕ, 1 ≤ j → ∀ y : Fin k → CuspOrPoint (CurveFamilyPointData C PL Gla m b) n t.1.1,
      (phA (CurveFamilyPointData C PL Gla m b) n k t ^ j) y = y →
      uMap PP (φ (extendPointByPlaces C PL Gla m b r₀ t j y)) =
        ∑ ν, unitGroupRingBracket (∏ i ∈ Finset.range j, w t ν ((phA (CurveFamilyPointData C PL Gla m b) n k t ^ i) y))) ∧
    (EulerProductSignedSet.euler (Finsupp.mapDomain (fun a : (IsLocalRing.ResidueField PP)ˣ => (a : IsLocalRing.ResidueField PP))
        (uMap PP (ps t)).coeff) : PowerSeries (IsLocalRing.ResidueField PP)) =
      ∏ ν, weightedOrbitZeta (phA (CurveFamilyPointData C PL Gla m b) n k t) (w t ν)) →
  ps ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N

def BeX (io : ValuationSubring (HE.Cl K) → kF (K := K) p →+* IsLocalRing.ResidueField PP)
    (te : (IsLocalRing.ResidueField PP)ˣ → Qbˣ) (q' : ℕ) : Prop :=
  ∀ N : ℕ, ∀ be ∈ DXf C PL ze m b (r₀ + N),
    teichmullerBracket C PL Gla m b PP io te q' be ∈ SupportedFixedPointFunctions C PL Gla m b PP RR r₀ AF N

open Classical in
def DefinableZeroSetsInRing : Prop := ∀ r, ∀ ta ∈ definableFunctionRing (TypeFamilyOnPlaces C PL ze m b) r, ∃ e ∈ RR r, ∀ x (hx : x ∈ AXs (CurveFamilyPointData C PL Gla m b) r),
  uMap PP (e x) = if ta (distinctPlacesPointToTypeObject x hx.2.1 m b) = 0 then 1 else 0

def DefinabilityFromPlaceWitnesses : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)
  (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)),
  PP.valuation (p : Qb) < 1 → GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces C PL ze m b) → PlaceFunctionDefinability →
  (∀ s ∈ PL, ∃ w : FrobeniusWitness C PL Gla m b, w.s = s) →
  ∀ r₁, BaseFamilyCalculus p l n PP C PL Gla (smG C PL Gla ze) r₁ m b RR → DefinableZeroSetsInRing C PL Gla ze m b PP RR

def DefinableValuesFirstClause : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)
  (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)),
  ∀ r₁, BaseFamilyCalculus p l n PP C PL Gla (smG C PL Gla ze) r₁ m b RR →
  ∀ (r₀ : ℕ) (AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1)))),
    X1 C PL Gla m b PP RR r₀ AF

def DefinableValuesSecondClause : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)
  (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)),
  PP.valuation (p : Qb) < 1 → GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces C PL ze m b) → DefinableZeroSetsInRing C PL Gla ze m b PP RR →
  ∀ r₁, BaseFamilyCalculus p l n PP C PL Gla (smG C PL Gla ze) r₁ m b RR →
  ∀ (r₀ : ℕ) (AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1)))),
    X2 C PL Gla ze m b PP RR r₀ AF

def DefinableValuesThirdClause : Prop := ∀ (p l n : ℕ) [Fact l.Prime] (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)
  (PP : ValuationSubring Qb) (RR : (r : ℕ) → Subring (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂)),
  PP.valuation (p : Qb) < 1 → WeightedOrbitEulerProduct → ∀ r₁, BaseFamilyCalculus p l n PP C PL Gla (smG C PL Gla ze) r₁ m b RR →
  ∀ (r₀ : ℕ) (AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1)))),
    X3 C PL Gla m b PP RR r₀ AF

end HR
end G
end PadicSections
