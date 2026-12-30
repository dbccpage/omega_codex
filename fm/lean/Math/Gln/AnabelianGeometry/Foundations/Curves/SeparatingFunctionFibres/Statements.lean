import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements

namespace PadicSections
namespace G

open PadicSections.B

def IsRankJumpData {k L : Type} [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L) (f : L) (d : ℕ)
    (H : L) (x : k) : Prop :=
  IsStableRankSetting k L p al {c} ∧ 2 < p ^ al ∧ 1 ≤ d ∧ HasPoleOnlyAt c f d ∧
  Algebra.IsSeparable (IntermediateField.adjoin k {f}) L ∧ H ∈ regularOffPlace c ∧ H ≠ 0 ∧ x ∉ gfBrV f d ∧
  ∀ P : HPlace k L, FunctionHasValueAtPlace P f x → P.1.valuation H = 1

def RankJumpComplementaryPowers : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L) (f : L)
  (d : ℕ) (H : L) (x : k) (a1 e r0 : ℕ), IsRankJumpData p al c f d H x → 1 ≤ a1 → 1 ≤ e → a1 + e = p ^ al - 1 →
  IsFunctionStableRank c (p ^ al) H r0 →
  {z : k | ∃ r, IsFunctionStableRank c (p ^ al) (H * (f - algebraMap k L x) ^ a1 * (f - algebraMap k L z) ^ e) r ∧
    r < r0 + d}.Finite

def RankGenericShiftGe : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L) (f : L)
  (d : ℕ) (H : L) (x : k) (a b r1 : ℕ), IsRankJumpData p al c f d H x →
  IsFunctionStableRank c (p ^ al) (H * (f - algebraMap k L x) ^ (a + b)) r1 →
  {t : k | ∃ r, IsFunctionStableRank c (p ^ al) (H * (f - algebraMap k L x) ^ a *
      (f - algebraMap k L x - algebraMap k L t) ^ b) r ∧ r < r1}.Finite

def RankJumpBinomialShift : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L) (f : L)
  (d : ℕ) (H : L) (x : k) (a b a1 r1 : ℕ), IsRankJumpData p al c f d H x →
  a + b = a1 + (p ^ al - 1) → 1 ≤ a1 → a1 ≤ p ^ al - 1 → a ≤ p ^ al - 1 → ¬ p ∣ Nat.choose b (p ^ al - 1 - a) →
  IsFunctionStableRank c (p ^ al) (H * (f - algebraMap k L x) ^ a1) r1 →
  {t : k | ∃ r, IsFunctionStableRank c (p ^ al) (H * (f - algebraMap k L x) ^ a *
      (f - algebraMap k L x - algebraMap k L t) ^ b) r ∧ r < r1 + d}.Finite

end G
end PadicSections
