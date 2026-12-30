import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GroupStatements

noncomputable section

namespace PadicSections
namespace G
namespace HR

def OpenSubgroupActsOnConstants : Prop := ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], p.Prime → B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    ∃ f : ℕ, 1 ≤ f ∧ (∀ s ∈ H, ∀ x ∈ HE.kSet (K := K) p, x ^ (p ^ f) = x → s x = x) ∧
      ∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ f)

def ExistsFrobeniusDegreeMultiple : Prop := ∀ (p l : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l →
    ∀ (PL : Set (ValuationSubring (HE.Cl K))), IsDensePlaceSet p PL →
    CharP (HE.Cl K) p → ∀ (H : Subgroup (HE.GK K)) (q f : ℕ), IsOpen (H : Set (HE.GK K)) → 1 ≤ f →
    q = p ^ f → (∀ s ∈ H, ∀ x ∈ HE.kSet (K := K) p, x ^ q = x → s x = x) →
    (∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ q) →
    ∀ S : Set (ValuationSubring K), S.Finite → ∃ u ∈ PL, HE.below u ∉ S ∧ ∃ n d : ℕ,
      HE.DegIs p u n ∧ ¬ l ∣ d ∧ n = f * d ∧ ∃ ph ∈ H, HE.Fr p ph u n ∧
        ∀ x ∈ HE.kSet (K := K) p, ph x = x ^ (q ^ d)

end HR
end G
end PadicSections
