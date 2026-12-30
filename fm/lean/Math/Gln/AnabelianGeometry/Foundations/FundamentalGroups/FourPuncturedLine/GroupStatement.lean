import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace TameCoverOfLine

open KummerReductionSourceData HE

def OpenNormalSubgroupTameQuotient : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F), c ≠ 0 → c ≠ 1 →
    ∀ N : Subgroup (GK (RatFunc F)), N ≤ (kz (F := F) p).fixingSubgroup →
      (∃ U : Set (GK (RatFunc F)), IsOpen U ∧ 1 ∈ U ∧
        ∀ g ∈ U, g ∈ (kz (F := F) p).fixingSubgroup → g ∈ N) →
      ∀ [(N.subgroupOf (kz (F := F) p).fixingSubgroup).Normal],
      Finite ((kz (F := F) p).fixingSubgroup ⧸ N.subgroupOf (kz (F := F) p).fixingSubgroup) →
      IsSolvable ((kz (F := F) p).fixingSubgroup ⧸ N.subgroupOf (kz (F := F) p).fixingSubgroup) →
      Nat.Coprime (Nat.card ((kz (F := F) p).fixingSubgroup ⧸
        N.subgroupOf (kz (F := F) p).fixingSubgroup)) p →
      (∀ w : ValuationSubring (Cl (RatFunc F)), w ≠ ⊤ → OffFour c w →
        ∀ g ∈ (kz (F := F) p).fixingSubgroup, InertAt g w → g ∈ N) →
      (∀ g ∈ (kz (F := F) p).fixingSubgroup, (∀ x ∈ MaximalSolvablePrimeToPExtension₂ p c, g x = x) → g ∈ N) ∧
      ∀ x : Cl (RatFunc F), IsSeparable (kz (F := F) p) x → (∀ g ∈ N, g x = x) → x ∈ MaximalSolvablePrimeToPExtension₂ p c

end TameCoverOfLine
end G
end PadicSections
