import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange

noncomputable section

open Classical

namespace PadicSections.G.SectionQuotientFieldDegree

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def SectionRatiosAt (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (Y : T.M) : Set Ω :=
  {a | ∃ (N : ℕ) (f g : T.M → Ω), 2 ≤ N ∧ f ∈ T.Sec (k0 K k Ω) N 0 ∧ g ∈ T.Sec (k0 K k Ω) N 0 ∧
    g Y ≠ 0 ∧ a = f Y / g Y}

def SectionRatioField (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (Y : T.M) : IntermediateField K Ω :=
  k0 K k Ω ⊔ IntermediateField.adjoin K (SectionRatiosAt K k Ω T Y)

def PointFieldOverBase (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (Y : T.M) : IntermediateField K Ω :=
  k0 K k Ω ⊔ T.fl Y

def DgQ : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, SectionRatioField K k Ω T X ≤ PointFieldOverBase K k Ω T X ∧ SectionRatioField K k Ω T (p • X) ≤ SectionRatioField K k Ω T X ∧
    PointFieldOverBase K k Ω T (p • X) ≤ PointFieldOverBase K k Ω T X

def DegreeGenericPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, T.Gen h (k0 K k Ω) X → T.Gen h (k0 K k Ω) (p • X)

def DegreeEquality : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X Y : T.M, T.Gen h (k0 K k Ω) X → T.Gen h (k0 K k Ω) Y →
    IntermediateField.relfinrank (SectionRatioField K k Ω T X) (PointFieldOverBase K k Ω T X) =
      IntermediateField.relfinrank (SectionRatioField K k Ω T Y) (PointFieldOverBase K k Ω T Y)

def DegreeFiniteness : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, T.Gen h (k0 K k Ω) X →
    IntermediateField.relfinrank (SectionRatioField K k Ω T (p • X)) (PointFieldOverBase K k Ω T X) ≠ 0

def DegreeCount : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ X : T.M, T.Gen h (k0 K k Ω) X →
    p ^ (2 * h) ≤ IntermediateField.relfinrank (SectionRatioField K k Ω T (p • X)) (SectionRatioField K k Ω T X)

end PadicSections.G.SectionQuotientFieldDegree
