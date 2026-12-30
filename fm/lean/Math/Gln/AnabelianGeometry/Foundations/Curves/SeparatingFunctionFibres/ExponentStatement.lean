import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.Statements
import Gln.AnabelianGeometry.Foundations.Combinatorics.Digits.CarriesAndWeight

namespace PadicSections
namespace G

open PadicSections.B

def negRepresentative (n : ℕ) (a : ZMod n) : ℕ := n - a.val

def ExistsProductForTwoMultipliers : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L) (f : L) (d : ℕ),
  IsStableRankSetting k L p al {c} → 2 < p ^ al → 1 ≤ d → HasPoleOnlyAt c f d →
  Algebra.IsSeparable (IntermediateField.adjoin k {f}) L →
  ∀ (F : Set k) (a b : ZMod (p ^ al - 1)) (k1 k2 : ℕ), F.Infinite →
    1 ≤ k1 → k1 ≤ p ^ al - 1 → 1 ≤ k2 → k2 ≤ p ^ al - 1 →
  ∃ (xs : Multiset k) (x y z : k), (∀ w ∈ xs, w ∈ F) ∧ x ∈ F ∧ y ∈ F ∧ z ∈ F ∧
    ∀ kk ∈ ({k1, k2} : Finset ℕ), ∀ r r' : ℕ,
      IsFunctionStableRank c (p ^ al) ((xs.map (fun w => f - algebraMap k L w)).prod ^ kk) r →
      IsFunctionStableRank c (p ^ al) (((xs.map (fun w => f - algebraMap k L w)).prod *
          (f - algebraMap k L x) ^ negRepresentative (p ^ al - 1) a * (f - algebraMap k L y) ^ negRepresentative (p ^ al - 1) b *
          (f - algebraMap k L z) ^ negRepresentative (p ^ al - 1) (-a - b)) ^ kk) r' →
      (r' : ℤ) - r = d * carryWeight p ((kk : ZMod (p ^ al - 1)) * a).val ((kk : ZMod (p ^ al - 1)) * b).val

end G
end PadicSections
