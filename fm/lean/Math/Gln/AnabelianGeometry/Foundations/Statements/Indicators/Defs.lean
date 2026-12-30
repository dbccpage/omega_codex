import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableZeros
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.ProjectionStatement
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace ObjectSetIndicators

open HR FrattiniFrame LabelledGroupData FrameLevelRelation GradedDefinability GeneralFamilyTypeFiniteness FamilyLimitIsomorphism

def B6 (F : Fam) (U : Ultrafilter ℕ) : Prop :=
    (∀ r j, Equivalence (rel (fr F U) r j)) ∧
    (∀ r j s, FinClOn (fun o : MarkedFamilyMember F => o.s = s) (rel (fr F U) r j)) ∧
    (∀ r j n (c : MarkedFamilyMember F), DefinableOnSize U (GeneralUltralimitsIsomorphic F U) MarkedFamilyMember.s n {o | rel (fr F U) r j c o}) ∧
    (∀ r j n (c : MarkedFamilyMember F), ∃ B : ℕ, ∀ o : MarkedFamilyMember F, o.s = n →
      {x | Ext F o x ∧ rel (fr F U) r j c x}.encard ≤ B ∨
        {x | Ext F o x ∧ ¬ rel (fr F U) r j c x}.encard ≤ B) ∧
    (∀ n (A : Set (MarkedFamilyMember F)), DefinableOnSize U (GeneralUltralimitsIsomorphic F U) MarkedFamilyMember.s n A →
      ∃ r, ∀ o o' : MarkedFamilyMember F, o.s = n → o'.s = n → rel (fr F U) r (F.m + r) o o' →
        (o ∈ A ↔ o' ∈ A))

open Classical in
def Ind (PP : ValuationSubring Qb) {F : Fam} {A : FrobeniusPointData} (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i))
    (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)) (s : ℕ) (Z : Set (MarkedFamilyMember F)) : Prop :=
  ∃ e ∈ RR s, ∀ x (hx : x ∈ AXs A s), uMap PP (e x) = if frobeniusPointObject io pt x hx.2.1 ∈ Z then 1 else 0

open Classical in
def A5 (PP : ValuationSubring Qb) {F : Fam} {A : FrobeniusPointData} (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i))
    (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)) (j₀ : ℕ) : Prop :=
  ∀ r j, j₀ ≤ j → ∀ y (hy : y ∈ AXs A r), ∃ e ∈ RR r, ∀ x (hx : x ∈ AXs A r),
      uMap PP (e x) = if LabelledGroupData.Same (objectDatum F j (frobeniusPointObject io pt x hx.2.1)) (objectDatum F j (frobeniusPointObject io pt y hy.2.1)) then 1 else 0

def objectClassLevelZero (F : Fam) (j : ℕ) (c : MarkedFamilyMember F) : Set (MarkedFamilyMember F) := {o | Same (objectDatum F j c) (objectDatum F j o)}

def IndicatorBooleanClosure : Prop :=
  ∀ (F : Fam) (A : FrobeniusPointData) (PP : ValuationSubring Qb) (r₁ : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)),
    ACalc2 PP A r₁ RR → ∀ (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i)) (s : ℕ),
    (∀ Z Z' : Set (MarkedFamilyMember F), (∀ o : MarkedFamilyMember F, o.s = s → (o ∈ Z ↔ o ∈ Z')) →
      Ind PP io pt RR s Z → Ind PP io pt RR s Z') ∧
    (∀ Z : Set (MarkedFamilyMember F), Ind PP io pt RR s Z → Ind PP io pt RR s Zᶜ) ∧
    (∀ (T : Type) [Finite T] (Z : T → Set (MarkedFamilyMember F)), (∀ t, Ind PP io pt RR s (Z t)) →
      Ind PP io pt RR s (⋂ t, Z t)) ∧
    (∀ (T : Type) [Finite T] (Z : T → Set (MarkedFamilyMember F)), (∀ t, Ind PP io pt RR s (Z t)) →
      Ind PP io pt RR s (⋃ t, Z t))

def UnramifiedTowerFamilyProposition : Prop := IndicatorBooleanClosure →
  ∀ (F : Fam) (A : FrobeniusPointData) (PP : ValuationSubring Qb) (r₁ : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)),
    ACalc2 PP A r₁ RR → ∀ (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i)) (j₀ : ℕ),
    A5 PP io pt RR j₀ →
    (∀ a b, a ≤ b → ∀ o o' : MarkedFamilyMember F, Same (objectDatum F b o) (objectDatum F b o') → Same (objectDatum F a o) (objectDatum F a o')) →
    (∀ j s, FinClOn (fun o : MarkedFamilyMember F => o.s = s) fun o o' => Same (objectDatum F j o) (objectDatum F j o')) →
    ∀ s j (c : MarkedFamilyMember F), Ind PP io pt RR s (objectClassLevelZero F j c)

def IndicatorProjection : Prop :=
  ∀ (F : Fam) (A : FrobeniusPointData) (PP : ValuationSubring Qb) (p : ℕ) (r₁ : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)),
    p.Prime → PP.valuation (p : Qb) < 1 → A.HasPeriodicPoints → ACalc2 PP A r₁ RR →
    ∀ (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i)) (s : ℕ), r₁ ≤ s →
    ∀ Z : Set (MarkedFamilyMember F), Ind PP io pt RR (s + 1) Z → ∀ B : ℕ,
    (∀ o : MarkedFamilyMember F, o.s = s → {x | Ext F o x ∧ x ∈ Z}.encard ≤ B ∨ {x | Ext F o x ∧ x ∉ Z}.encard ≤ B) →
    Ind PP io pt RR s {o | ∃ x, Ext F o x ∧ x ∈ Z}

def IndicatorHigherClasses : Prop := IndicatorBooleanClosure →
  ∀ (F : Fam) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → B6 F U →
  ∀ (A : FrobeniusPointData) (PP : ValuationSubring Qb) (r₁ : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)),
    ACalc2 PP A r₁ RR → ∀ (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i)),
    (∀ s j (c : MarkedFamilyMember F), Ind PP io pt RR s (objectClassLevelZero F j c)) →
    (∀ s, r₁ ≤ s → ∀ Z : Set (MarkedFamilyMember F), Ind PP io pt RR (s + 1) Z → ∀ B : ℕ,
      (∀ o : MarkedFamilyMember F, o.s = s → {x | Ext F o x ∧ x ∈ Z}.encard ≤ B ∨ {x | Ext F o x ∧ x ∉ Z}.encard ≤ B) →
      Ind PP io pt RR s {o | ∃ x, Ext F o x ∧ x ∈ Z}) →
    ∀ r s, r₁ ≤ s → ∀ j (c : MarkedFamilyMember F), Ind PP io pt RR s {o | rel (fr F U) r j c o}

def IndicatorDefinableZeroSet : Prop := IndicatorBooleanClosure →
  ∀ (F : Fam) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → B6 F U →
  ∀ (A : FrobeniusPointData) (PP : ValuationSubring Qb) (r₁ : ℕ) (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)),
    ACalc2 PP A r₁ RR → ∀ (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i)),
    (∀ r s, r₁ ≤ s → ∀ j (c : MarkedFamilyMember F), Ind PP io pt RR s {o | rel (fr F U) r j c o}) →
    ∀ r, r₁ ≤ r → ∀ ta ∈ definableFunctionRing F r, Ind PP io pt RR r {o | ta o = 0}

end ObjectSetIndicators
end G
end PadicSections
