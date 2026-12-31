import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def AffinePointHasPlace : Prop := ∀ (Om F : Type u) [Field Om] [Field F] [Algebra Om F] (f : Om[X])
  (C : KCurve Om F f) (a b : Om), b ^ 2 = aeval a f → ∃ V, C.IsFirstChartPoint V a b

def TorsionClassPointAlgebraic : Prop := ∀ (Om F : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] [Field F]
  [Algebra Om F] (f : Om[X]) (g : ℕ) (C : KCurve Om F f), KSmooth f g → 2 ≤ g →
  (∀ i, IsAlgebraic ℚ (f.coeff i)) → ∀ a b : Om, b ^ 2 = aeval a f → ∀ n : ℕ, 1 ≤ n →
  n • C.kap (a, b) = 0 → IsAlgebraic ℚ a ∧ IsAlgebraic ℚ b

def AlgebraicMemRangeAlgebraicClosure : Prop := ∀ (Om : Type u) [Field Om] [CharZero Om] (j : AlgebraicClosure ℚ →+* Om)
  (z : Om), IsAlgebraic ℚ z → z ∈ Set.range j

def ClassGroupBaseChange : Prop := ∀ (Om Om' F F' : Type u) [Field Om] [IsAlgClosed Om] [Field Om']
  [IsAlgClosed Om'] [Field F] [Algebra Om F] [Field F'] [Algebra Om' F'] (j : Om →+* Om')
  (f : Om[X]) (g : ℕ) (C : KCurve Om F f) (C' : KCurve Om' F' (f.map j)), KSmooth f g →
  ∃ bc : B.Pic Om F →+ B.Pic Om' F', Function.Injective bc ∧
    ∀ a b : Om, b ^ 2 = aeval a f → bc (DivisorClass₂ (C.ptDiv a b)) = DivisorClass₂ (C'.ptDiv (j a) (j b))

def SameResidueClassNormBound : Prop := ∀ (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om]
  (O : ValuationSubring Om) (fO : O[X]) (g : ℕ) (F : Type u) [Field F] [Algebra Om F]
  (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  (C : KCurve Om F (fO.map (algebraMap O Om)))
  (_Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))), HasHyperellipticGoodReduction O fO g →
  ∀ R, IsGenericBasePoints O C g R → ∀ a b a' b' : O,
    (b : Om) ^ 2 = aeval (a : Om) (fO.map (algebraMap O Om)) →
    (b' : Om) ^ 2 = aeval (a' : Om) (fO.map (algebraMap O Om)) →
    IsLocalRing.residue O a = IsLocalRing.residue O a' →
    IsLocalRing.residue O b = IsLocalRing.residue O b' →
    ((IsLocalRing.residue O b ≠ 0 ∧
      S1NormLe O C g R (C.kap ((a : Om), (b : Om)) - C.kap ((a' : Om), (b' : Om)))
        (O.valuation ((a : Om) - a'))) ∨
     (IsLocalRing.residue O b = 0 ∧
      S1NormLe O C g R (C.kap ((a : Om), (b : Om)) - C.kap ((a' : Om), (b' : Om)))
        (O.valuation ((b : Om) - b'))))

end K
end PadicSections

end
