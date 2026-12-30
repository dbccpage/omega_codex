import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Defs
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.Statements

namespace PadicSections
namespace G

open PadicSections.B
open Classical

def IsFrobeniusPowerOperator {k L : Type} [Field k] [Field L] [Algebra k L] (C : Set (HPlace k L)) (D : HDiv k L)
    (q : ℕ) (H : L) (T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D) : Prop :=
  ∀ x : L, T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (H * x ^ q)

def IsOperatorStableRank {k L : Type} [Field k] [Field L] [Algebra k L] (C : Set (HPlace k L)) (D : HDiv k L)
    (q : ℕ) (H : L) (r : ℕ) : Prop :=
  ∃ T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D, IsFrobeniusPowerOperator C D q H T ∧ stableRank k T = r

def IsStableRankSetting (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (C : Set (HPlace k L)) : Prop :=
  IsAlgClosed k ∧ p.Prime ∧ CharP k p ∧ 1 ≤ al ∧ IsFunField k L ∧ C.Finite ∧ C.Nonempty

def StableRankAddPlace : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (C : Set (HPlace k L)),
  IsStableRankSetting k L p al C → ∀ (D : HDiv k L) (H : L), 0 < D.deg → H ∈ LSp ((p ^ al - 1 : ℤ) • D) →
  (∃ T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D, IsFrobeniusPowerOperator C D (p ^ al) H T) ∧
  ∀ (x : HPlace k L) (r r' : ℕ), IsOperatorStableRank C D (p ^ al) H r → IsOperatorStableRank C (D + Finsupp.single x 1) (p ^ al) H r' →
    r' = r + (if HasPoleOrderAt x H ((p ^ al - 1 : ℤ) * D x) then 1 else 0)

def IsFunctionStableRank {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (q : ℕ) (H : L) (r : ℕ) : Prop :=
  ∃ (j : ℤ) (h : ℤ), 1 ≤ j ∧ HasPoleOrderAt c H h ∧ h < (q - 1 : ℤ) * j ∧ IsOperatorStableRank {c} (placeMultipleDivisor c j) q H r

def FunctionStableRankLevelIndep : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L) (g : ℤ),
  IsStableRankSetting k L p al {c} → IsGenus k L g → ∀ H ∈ regularOffPlace c, H ≠ 0 →
  (∃ r, IsFunctionStableRank c (p ^ al) H r) ∧
  ∀ (j h : ℤ) (r r' : ℕ), 1 ≤ j → HasPoleOrderAt c H h → h < (p ^ al - 1 : ℤ) * j →
    IsOperatorStableRank {c} (placeMultipleDivisor c j) (p ^ al) H r → IsFunctionStableRank c (p ^ al) H r' → r = r' ∧ (r : ℤ) ≤ g - 1 + j

def FunctionStableRankPowMul : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (p al : ℕ) (c : HPlace k L),
  IsStableRankSetting k L p al {c} → ∀ H ∈ regularOffPlace c, H ≠ 0 → ∀ r : ℕ, IsFunctionStableRank c (p ^ al) H r →
  IsFunctionStableRank c (p ^ al) (H ^ p) r ∧
  ∀ y ∈ regularOffPlace c, y ≠ 0 → {x : HPlace k L | x ≠ c ∧ x.1.valuation y < 1 ∧ x.1.valuation H = 1}.Finite ∧
    IsFunctionStableRank c (p ^ al) (H * y ^ (p ^ al - 1))
      (r + Nat.card {x : HPlace k L // x ≠ c ∧ x.1.valuation y < 1 ∧ x.1.valuation H = 1})

end G
end PadicSections
