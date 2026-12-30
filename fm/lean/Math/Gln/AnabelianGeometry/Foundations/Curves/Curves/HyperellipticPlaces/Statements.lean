import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def PlaceAtSomeChartPoint : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ V : PadicSections.B.HPlace K F,
  (∃ a b : K, C.IsFirstChartPoint V a b) ∨ ∃ w : K, C.IsSecondChartPoint g V 0 w

def PlacePointOnCurve : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ V : PadicSections.B.HPlace K F,
  (∀ a b : K, C.IsFirstChartPoint V a b → b ^ 2 = f.eval a) ∧ ∀ w : K, C.IsSecondChartPoint g V 0 w → w ^ 2 = f.coeff (2 * g + 2)

def CurvePointHasPlace : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g →
  (∀ a b : K, b ^ 2 = f.eval a → ∃ V : PadicSections.B.HPlace K F, C.IsFirstChartPoint V a b) ∧
  ∀ w : K, w ^ 2 = f.coeff (2 * g + 2) → ∃ V : PadicSections.B.HPlace K F, C.IsSecondChartPoint g V 0 w

def CurvePointPlaceUnique : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ V V' : PadicSections.B.HPlace K F,
  (∀ a b : K, C.IsFirstChartPoint V a b → C.IsFirstChartPoint V' a b → V = V') ∧ ∀ w : K, C.IsSecondChartPoint g V 0 w → C.IsSecondChartPoint g V' 0 w → V = V'

def HyperellipticUniformizers : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ V : PadicSections.B.HPlace K F,
  (∀ a b : K, C.IsFirstChartPoint V a b → b ≠ 0 → PadicSections.B.IsUnif V (C.x - algebraMap K F a)) ∧
  (∀ a : K, C.IsFirstChartPoint V a 0 → PadicSections.B.IsUnif V C.y) ∧
  (∀ w : K, C.IsSecondChartPoint g V 0 w → w ≠ 0 → PadicSections.B.IsUnif V C.x⁻¹) ∧
  (C.IsSecondChartPoint g V 0 0 → PadicSections.B.IsUnif V (C.y / C.x ^ (g + 1)))

def HyperellipticPlaceDegreeOne : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ V : PadicSections.B.HPlace K F, V.deg = 1

def HyperellipticDivisorExistsUnique : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ h : F, h ≠ 0 →
  (∃ D : PadicSections.B.HDiv K F, PadicSections.B.IsDivOf K F h D) ∧
  ∀ D D' : PadicSections.B.HDiv K F, PadicSections.B.IsDivOf K F h D → PadicSections.B.IsDivOf K F h D' → D = D'

def HyperellipticPrincipalDegreeZero : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ (h : F) (D : PadicSections.B.HDiv K F), h ≠ 0 → PadicSections.B.IsDivOf K F h D →
  PadicSections.B.HDiv.deg D = 0

def HyperellipticPolelessConstant : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X]) (g : ℕ)
  (C : KCurve K F f), KSmooth f g → ∀ h : F, PadicSections.B.InL (0 : PadicSections.B.HDiv K F) h → h ∈ Set.range (algebraMap K F)

def HyperellipticRiemannRochLowerBound : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (f : K[X]) (g : ℕ) (_C : KCurve K F f), KSmooth f g → ∀ D : PadicSections.B.HDiv K F,
    (g : ℤ) ≤ PadicSections.B.HDiv.deg D → ∃ h : F, h ≠ 0 ∧ PadicSections.B.InL D h

end K
end PadicSections

end
