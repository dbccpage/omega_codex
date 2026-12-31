import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Statement

universe u

namespace PadicSections
namespace Y

open B

def BaseCurveData (K' FZ : Type u) [Field K'] [Field FZ] [Algebra K' FZ] (zs : HPlace K' FZ)
    (q : ℕ) [Fact q.Prime] (ι : K' →+* ℂ_[q]) (m : ℕ) (f : FZ) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ) : Prop :=
  IsAlgClosed K' ∧ CharZero K' ∧ IsFunField K' FZ ∧ 1 ≤ m ∧
  IsDivOf K' FZ f ((q ^ m : ℕ) • D) ∧
  G.NoDefect ∧ IsAlgClosed (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) ∧
  IsNonHyperelliptic (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb ∧
  IsGenus K' FZ g ∧ G.genus = g ∧ 2 ≤ g ∧
  f ∈ G.A ∧ G.A.valuation f = 1 ∧
  zs.deg = 1 ∧ V.IsValueAtPlace zs f 1 ∧
  ∃ (hR : G.DegreeOnePlaceReductionUnique) (hz : zs.deg = 1),
    G.redDiv2 hR D ∉ Prin (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb ∧
    (q ^ (m - 1) : ℕ) • G.redDiv2 hR D ∉
      Prin (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb ∧
    (∀ V : HPlace K' FZ, D V ≠ 0 → ¬ G.RedAt V (G.redPt2 hR zs hz)) ∧
    IsUnif (G.redPt2 hR zs hz) (G.red f - 1)

def CoverCurveData (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ]
    [Algebra K' FY] [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (n : ℕ) (ζ : K') (f : FZ) (y : FY) :
    Prop :=
  IsFunField K' FY ∧
  (∀ c : K', algebraMap FZ FY (algebraMap K' FZ c) = algebraMap K' FY c) ∧
  ζ ^ n = 1 ∧ ζ ≠ 1 ∧ algebraMap FZ FY f = y ^ n ∧
  IntermediateField.adjoin FZ ({y} : Set FY) = ⊤ ∧
  τ'.σ y = algebraMap K' FY ζ * y ∧ (∀ a : FZ, τ'.σ (algebraMap FZ FY a) = algebraMap FZ FY a)

def CurveAndCoverData (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ]
    [Algebra K' FY] [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ) : Prop :=
  BaseCurveData K' FZ zs q ι m f D Fb G g ∧ CoverCurveData K' FZ FY τ' (q ^ m) ζ f y

end Y
end PadicSections
