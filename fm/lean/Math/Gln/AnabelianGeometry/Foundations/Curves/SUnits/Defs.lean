import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerClasses.Structure

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

def IsUnitOffPlaces {ka K' : Type} [Field ka] [Field K'] [Algebra ka K'] (S : Set (ValuationSubring K'))
    (u : K') : Prop :=
  u ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K') ka, v ∉ S → v.valuation u = 1

def KummerCocycleUnramifiedOff : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K']
    [CharP K' p], B.IsFunField ka K' → ∀ (S : Set (ValuationSubring K')), S.Finite →
    ∀ (N : ℕ), 1 ≤ N → ¬ p ∣ N →
    ∀ (c : GK K' → Cl K'), (∀ g, c g ^ N = 1) → (∀ g h, c (g * h) = c g * g (c h)) →
    (∃ U : Subgroup (GK K'), IsOpen (U : Set (GK K')) ∧ ∀ g ∈ U, c g = 1) →
    (∀ w : ValuationSubring (Cl K'), w ≠ ⊤ → below w ∉ S → ∀ g, InertAt g w → c g = 1) →
    ∃ (b : K') (β : Cl K'), b ≠ 0 ∧ β ^ N = algebraMap K' (Cl K') b ∧ (∀ g, c g = g β / β) ∧
      ∀ v ∈ PlacesOverSubfield (K := K') ka, v ∉ S → ∃ t : K', t ≠ 0 ∧ v.valuation b = v.valuation t ^ N

def FixedRootMemBaseField : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K' : Type) [Field K'] [CharP K' p] (N : ℕ), 1 ≤ N → ¬ p ∣ N →
    ∀ d : Cl K', (∀ g : GK K', g d = d) → d ^ N ∈ Set.range (algebraMap K' (Cl K')) →
      d ∈ Set.range (algebraMap K' (Cl K'))

def PicardSClassGroupExponent : Prop :=
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'], B.IsFunField ka K' →
    ∀ S : Set (ValuationSubring K'), S.Finite → S ⊆ PlacesOverSubfield (K := K') ka →
    ∃ S' : Set (ValuationSubring K'), S ⊆ S' ∧ S'.Finite ∧ S' ⊆ PlacesOverSubfield (K := K') ka ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → ∀ b : K', b ≠ 0 →
        (∀ v ∈ PlacesOverSubfield (K := K') ka, v ∉ S' → ∃ t : K', t ≠ 0 ∧ v.valuation b = v.valuation t ^ (m * k)) →
        ∃ s g : K', IsUnitOffPlaces (ka := ka) S' s ∧ g ≠ 0 ∧ b = s * g ^ k

def SUnitBasisModConstants : Prop :=
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'], B.IsFunField ka K' →
    ∀ S : Set (ValuationSubring K'), S.Finite → S ⊆ PlacesOverSubfield (K := K') ka →
    ∃ (r : ℕ) (u : Fin r → K'), (∀ i, IsUnitOffPlaces (ka := ka) S (u i)) ∧
      (∀ s, IsUnitOffPlaces (ka := ka) S s → ∃ (z : ka) (a : Fin r → ℤ), s = algebraMap ka K' z * ∏ i, u i ^ a i) ∧
      ∀ (z : ka) (a : Fin r → ℤ), algebraMap ka K' z * ∏ i, u i ^ a i = 1 → a = 0

end KummerReductionSourceData
end G
end PadicSections
