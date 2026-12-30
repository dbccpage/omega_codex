import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Decomposition

noncomputable section

namespace PadicSections
namespace G

open HE

def IsKummerFieldSetting (p : ℕ) (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L) : Prop :=
  p.Prime ∧ B.IsFunField ka K ∧ (∀ a : K, algebraMap K (Cl K) a ∈ L) ∧
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) ∧
    (letI := SubfieldInclusionAlgebra hL
     IsAlgClosed (ClosureConstantField (K := K) p) ∧ B.IsFunField (ClosureConstantField (K := K) p) L)

def FunctionHasUniqueDivisorDegZero : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L : Subfield (HE.Cl K)) (hL : ClosureConstantField (K := K) p ≤ L), IsKummerFieldSetting p ka K L hL →
    letI := SubfieldInclusionAlgebra hL
    (∀ f : L, f ≠ 0 → ∃ D : B.HDiv (ClosureConstantField (K := K) p) L,
      B.IsDivOf (ClosureConstantField (K := K) p) L f D ∧ D ∈ B.DegreeZeroDivisors (ClosureConstantField (K := K) p) L) ∧
    ∀ (f : L) (D D' : B.HDiv (ClosureConstantField (K := K) p) L), f ≠ 0 →
      B.IsDivOf (ClosureConstantField (K := K) p) L f D → B.IsDivOf (ClosureConstantField (K := K) p) L f D' → D = D'

def UnramifiedCharIsKummerChar : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L : Subfield (HE.Cl K)) (hL : ClosureConstantField (K := K) p ≤ L), IsKummerFieldSetting p ka K L hL →
    letI := SubfieldInclusionAlgebra hL
    ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → ∀ χ : GK K → Cl K, IsUnramifiedGeometricCharacter n L χ →
      ∃ f : L, f ≠ 0 ∧ ∃ α : Cl K, α ^ n = (f : Cl K) ∧ ∀ g ∈ GeometricGroupOfSubfield L, g α = χ g * α

def GeomFixedRootMemField : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L : Subfield (HE.Cl K)) (hL : ClosureConstantField (K := K) p ≤ L), IsKummerFieldSetting p ka K L hL →
    letI := SubfieldInclusionAlgebra hL
    ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → ∀ β : Cl K, (∀ g ∈ GeometricGroupOfSubfield L, g β = β) →
      β ^ n ∈ L → β ∈ L

def RootInertiaFixedIffDivisorDvd : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L : Subfield (HE.Cl K)) (hL : ClosureConstantField (K := K) p ≤ L), IsKummerFieldSetting p ka K L hL →
    letI := SubfieldInclusionAlgebra hL
    ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → ∀ f : L, f ≠ 0 → ∀ α : Cl K, α ^ n = (f : Cl K) →
      ((∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ GeometricGroupOfSubfield L, InertAt g w → g α = α) ↔
        ∃ D : B.HDiv (ClosureConstantField (K := K) p) L, B.IsDivOf (ClosureConstantField (K := K) p) L f (n • D))

def AutInducesDivisorMap : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L : Subfield (HE.Cl K)) (hL : ClosureConstantField (K := K) p ≤ L), IsKummerFieldSetting p ka K L hL →
    letI := SubfieldInclusionAlgebra hL
    ∀ s : GK K, (∀ x : Cl K, s x ∈ L ↔ x ∈ L) →
      ∃ σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L, (∀ x : L, ((σ.σ x : L) : Cl K) = s x) ∧
        ∀ (f : L) (D : B.HDiv (ClosureConstantField (K := K) p) L), B.IsDivOf (ClosureConstantField (K := K) p) L f D →
          B.IsDivOf (ClosureConstantField (K := K) p) L (σ.σ f) (B.HDiv.push σ D)

def ConstOfNoZerosNoPoles : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L : Subfield (HE.Cl K)) (hL : ClosureConstantField (K := K) p ≤ L), IsKummerFieldSetting p ka K L hL →
    letI := SubfieldInclusionAlgebra hL
    ∀ f : L, f ≠ 0 → B.IsDivOf (ClosureConstantField (K := K) p) L f 0 →
      ∃ c : ClosureConstantField (K := K) p, (f : Cl K) = (c : Cl K)

end G
end PadicSections

end
