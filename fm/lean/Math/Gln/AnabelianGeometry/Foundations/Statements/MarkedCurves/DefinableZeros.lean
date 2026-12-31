import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.WeightedAbstractCalculus
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData

noncomputable section

namespace PadicSections
namespace G
namespace HR

open FrattiniFrame

def NonCuspidalPlaces (F : Fam) (i : F.I) : Type := {V : B.HPlace F.k (F.L i) // ∀ c, V ≠ F.S i c}

def frobeniusPointObject {F : Fam} {A : FrobeniusPointData} (io : A.I → F.I) (pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i)) {r : ℕ} (x : PointTupleWithDegree A r)
    (h : Function.Injective x.2.2) : MarkedFamilyMember F where
  i := io x.1
  s := r
  P := fun j => (pt x.1 (x.2.2 j)).1
  inj := fun _ _ hab => h ((pt x.1).injective (Subtype.ext hab))
  off := fun a c => (pt x.1 (x.2.2 a)).2 c

open Classical in
def PlaceFunctionDefinability : Prop :=
  ∀ (F : Fam), GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses F → ∀ (A : FrobeniusPointData), A.HasPeriodicPoints → ∀ (PP : ValuationSubring Qb) (r₁ : ℕ)
    (RR : (r : ℕ) → Subring (PointTupleWithDegree A r → UnitsGroupRing₂)), ACalc2 PP A r₁ RR → PP.valuation (F.p : Qb) < 1 →
  ∀ (io : A.I → F.I), Function.Surjective io → ∀ pt : ∀ i, A.Pt i ≃ NonCuspidalPlaces F (io i), (∀ i, (A.Dg i).Nonempty) →
  ∀ j₀ : ℕ, (∀ r j, j₀ ≤ j → ∀ y (hy : y ∈ AXs A r), ∃ e ∈ RR r, ∀ x (hx : x ∈ AXs A r),
      uMap PP (e x) = if LabelledGroupData.Same (objectDatum F j (frobeniusPointObject io pt x hx.2.1)) (objectDatum F j (frobeniusPointObject io pt y hy.2.1)) then 1 else 0) →
  ∀ r, r₁ ≤ r → ∀ ta ∈ definableFunctionRing F r, ∃ e ∈ RR r, ∀ x (hx : x ∈ AXs A r),
    uMap PP (e x) = if ta (frobeniusPointObject io pt x hx.2.1) = 0 then 1 else 0

end HR
end G
end PadicSections
