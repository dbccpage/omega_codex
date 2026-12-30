import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

structure KCurve (Om : Type u) [Field Om] (F : Type u) [Field F] [Algebra Om F] (f : Om[X]) where
  x : F
  y : F
  eq : y ^ 2 = aeval x f
  tr : Transcendental Om x
  gen : IntermediateField.adjoin Om ({x, y} : Set F) = ⊤

def KSmooth {Om : Type u} [Field Om] (f : Om[X]) (g : ℕ) : Prop :=
  1 ≤ g ∧ (2 : Om) ≠ 0 ∧ Squarefree f ∧ (f.natDegree = 2 * g + 1 ∨ f.natDegree = 2 * g + 2)

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

def KCurve.IsFirstChartPoint (C : KCurve Om F f) (V : B.HPlace Om F) (a b : Om) : Prop :=
  V.1.valuation (C.x - algebraMap Om F a) < 1 ∧ V.1.valuation (C.y - algebraMap Om F b) < 1

def KCurve.IsSecondChartPoint (C : KCurve Om F f) (g : ℕ) (V : B.HPlace Om F) (u w : Om) : Prop :=
  V.1.valuation (C.x⁻¹ - algebraMap Om F u) < 1 ∧
    V.1.valuation (C.y / C.x ^ (g + 1) - algebraMap Om F w) < 1

open Classical in
def KCurve.ptDiv (C : KCurve Om F f) (a b : Om) : B.HDiv Om F :=
  if h : ∃ V, C.IsFirstChartPoint V a b then Finsupp.single h.choose 1 else 0

def KCurve.kap (C : KCurve Om F f) (c : Om × Om) : B.Pic Om F :=
  QuotientAddGroup.mk (C.ptDiv c.1 c.2 - C.ptDiv c.1 (-c.2))

def DivisorClass₂ (D : B.HDiv Om F) : B.Pic Om F := QuotientAddGroup.mk D

def KCurve.Lifts (C : KCurve Om F f) (σ : Om ≃+* Om) (s : F ≃+* F) : Prop :=
  (∀ c : Om, s (algebraMap Om F c) = algebraMap Om F (σ c)) ∧ s C.x = C.x ∧ s C.y = C.y

variable (O : ValuationSubring Om)

def HasHyperellipticGoodReduction (fO : O[X]) (g : ℕ) : Prop :=
  1 ≤ g ∧ IsUnit (2 : O) ∧ fO.natDegree ≤ 2 * g + 2 ∧
    Squarefree (fO.map (IsLocalRing.residue O)) ∧
    2 * g + 1 ≤ (fO.map (IsLocalRing.residue O)).natDegree

variable {O}

def KRedPt {fO : O[X]} {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (C : KCurve Om F (fO.map (algebraMap O Om)))
    (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))) (g : ℕ)
    (V : B.HPlace Om F) (W : B.HPlace (IsLocalRing.ResidueField O) Fb) : Prop :=
  (∃ a b : O, C.IsFirstChartPoint V a b ∧ Cb.IsFirstChartPoint W (IsLocalRing.residue O a) (IsLocalRing.residue O b)) ∨
  (∃ u w : O, C.IsSecondChartPoint g V u w ∧ Cb.IsSecondChartPoint g W (IsLocalRing.residue O u) (IsLocalRing.residue O w))

def KIsRed {fO : O[X]} {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (C : KCurve Om F (fO.map (algebraMap O Om)))
    (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))) (g : ℕ)
    (red : B.Pic Om F →+ B.Pic (IsLocalRing.ResidueField O) Fb) : Prop :=
  ∀ V W, KRedPt C Cb g V W → red (DivisorClass₂ (Finsupp.single V 1)) = DivisorClass₂ (Finsupp.single W 1)

end K
end PadicSections

end
