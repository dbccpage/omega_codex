import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Statement
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.CurveAndCoverData

universe u

namespace PadicSections
namespace Y

open B

def IsExpansionWithPoleBound {K' FY : Type u} [Field K'] [Field FY] [Algebra K' FY] {q : ℕ} [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (φ : FY →ₐ[K'] LaurentSeries K') (g : FY) (N : ℕ)
    (s : PowerSeries (PadicComplexInt q)) : Prop :=
  ∀ i : ℤ, ι ((φ g).coeff i) =
    if -(N : ℤ) ≤ i then ((PowerSeries.coeff (Int.toNat (i + N)) s : PadicComplexInt q) : ℂ_[q])
    else 0

noncomputable def OneAddXSignPow {O : Type u} [CommRing O] (ε : ℤ) : PowerSeries O :=
  if ε = 1 then 1 + PowerSeries.X else PowerSeries.mk fun i => (-1 : O) ^ i

def KummerValueRootOfUnity : Prop :=
  ∀ (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
    [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g →
    ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 →
      ∃ c₀ : K', c₀ ^ (q ^ m) = 1 ∧ V.IsValueAtPlace Q y c₀ ∧ IsUnif Q (algebraMap K' FY c₀⁻¹ * y - 1)

def PlaceExpansionExists : Prop :=
  ∀ (K' F : Type u) [Field K'] [Field F] [Algebra K' F], IsAlgClosed K' → IsFunField K' F →
    ∀ (Q : HPlace K' F) (t : F), IsUnif Q t → ∃ φ : F →ₐ[K'] LaurentSeries K', V.IsLaurentExpansionAt Q t φ

def HolomorphicFormExpansion : Prop :=
  ∀ (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
    [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g →
    ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 → ∀ c₀ : K', c₀ ^ (q ^ m) = 1 →
      V.IsValueAtPlace Q y c₀ → ∀ φ : FY →ₐ[K'] LaurentSeries K',
      V.IsLaurentExpansionAt Q (algebraMap K' FY c₀⁻¹ * y - 1) φ →
      ∃ (ε : ℤ) (h : PowerSeries (PadicComplexInt q)) (gth : FY), (ε = 1 ∨ ε = -1) ∧
        IsUnit (PowerSeries.constantCoeff h) ∧
        PadicSections.O.FormIn 0 (gth • PadicSections.O.dd (k := K') (algebraMap K' FY c₀⁻¹ * y - 1)) ∧
        IsExpansionWithPoleBound ι φ gth 0 (OneAddXSignPow ε * h.subst ((1 + PowerSeries.X) ^ (q ^ m) - 1) *
          (((q ^ m : ℕ) : PowerSeries (PadicComplexInt q)) * (1 + PowerSeries.X) ^ (q ^ m - 1)))

def ScaledFunctionExpansion : Prop :=
  ∀ (K' FZ FY : Type u) [Field K'] [Field FZ] [Field FY] [Algebra K' FZ] [Algebra K' FY]
    [Algebra FZ FY] (τ' : ConstantPreservingAut₃ K' FY) (zs : HPlace K' FZ) (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (m : ℕ) (ζ : K') (f : FZ) (y : FY) (D : HDiv K' FZ)
    (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap ι)) Fb]
    (G : V.GoodRed K' ((PadicComplexInt q).comap ι) FZ Fb) (g : ℤ),
    CurveAndCoverData K' FZ FY τ' zs q ι m ζ f y D Fb G g →
    ∀ Q : HPlace K' FY, Q.1.comap (algebraMap FZ FY) = zs.1 → ∀ c₀ : K', c₀ ^ (q ^ m) = 1 →
      V.IsValueAtPlace Q y c₀ → ∀ φ : FY →ₐ[K'] LaurentSeries K',
      V.IsLaurentExpansionAt Q (algebraMap K' FY c₀⁻¹ * y - 1) φ →
      ∀ (N : ℕ) (k : FY), 1 ≤ N →
        IsDivOf K' FY k (N • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1)) →
        ∃ (c : K') (π w₁ : PadicComplexInt q) (K ep : PowerSeries (PadicComplexInt q)),
          c ≠ 0 ∧ π ≠ 0 ∧ ¬ IsUnit π ∧ ((q ^ m : ℕ) : PadicComplexInt q) ∈ Ideal.span {π} ∧
          (∃ j : ℕ, π ^ j ∈ Ideal.span {((q ^ m : ℕ) : PadicComplexInt q)}) ∧
          w₁ ∈ Ideal.span {π} ∧ (((1 + w₁ : PadicComplexInt q)) : ℂ_[q]) = ι ζ⁻¹ ∧
          K = (PowerSeries.X - PowerSeries.C w₁) ^ N * ep ∧
          (∀ i : ℕ, PowerSeries.coeff i (K - PowerSeries.X ^ N) ∈ Ideal.span {π}) ∧
          IsExpansionWithPoleBound ι φ (algebraMap K' FY c * k) N K

def ResidueTheoremOnExpansion : Prop :=
  ∀ (K' F : Type u) [Field K'] [Field F] [Algebra K' F], IsAlgClosed K' → CharZero K' →
    IsFunField K' F → ∀ (Q : HPlace K' F) (t : F) (φ : F →ₐ[K'] LaurentSeries K'),
    V.IsLaurentExpansionAt Q t φ → ∀ (g : F) (M : ℕ),
      PadicSections.O.FormIn (M • Finsupp.single Q (1 : ℤ)) (g • PadicSections.O.dd (k := K') t) → (φ g).coeff (-1) = 0

def FormPolesAtSinglePlace : Prop :=
  ∀ (K' F : Type u) [Field K'] [Field F] [Algebra K' F] (Q Q' : HPlace K' F) (t k gth : F)
    (c : K') (N a : ℕ),
    IsDivOf K' F k (N • (Finsupp.single Q' (1 : ℤ) - Finsupp.single Q 1)) →
    PadicSections.O.FormIn 0 (gth • PadicSections.O.dd (k := K') t) →
    PadicSections.O.FormIn ((a * N) • Finsupp.single Q (1 : ℤ))
      (((algebraMap K' F c * k - 1) ^ a * gth) • PadicSections.O.dd (k := K') t)

def ExpansionPowerProduct : Prop :=
  ∀ (K' F : Type u) [Field K'] [Field F] [Algebra K' F] (q : ℕ) [Fact q.Prime]
    (ι : K' →+* ℂ_[q]) (φ : F →ₐ[K'] LaurentSeries K') (g g' : F) (N a : ℕ)
    (K th : PowerSeries (PadicComplexInt q)),
    IsExpansionWithPoleBound ι φ g N K → IsExpansionWithPoleBound ι φ g' 0 th →
    IsExpansionWithPoleBound ι φ ((g - 1) ^ a * g') (a * N) ((K - PowerSeries.X ^ N) ^ a * th)

def BinomialUnitSeriesValue : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] (π w₁ : O) (ε : ℤ), (ε = 1 ∨ ε = -1) →
    (1 + PowerSeries.X) * PowerSeries.derivative (R := O) (OneAddXSignPow ε) = (ε : O) • OneAddXSignPow ε ∧
    PowerSeries.constantCoeff (OneAddXSignPow (O := O) ε) = 1 ∧
    (IsAdicComplete (Ideal.span {π}) O → w₁ ∈ Ideal.span {π} → w₁ ≠ 0 →
      ∃ eζ : O, IsAdicSeriesValue π (OneAddXSignPow ε) w₁ eζ ∧ eζ ≠ 1)

def PadicComplexIntAdicComplete : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (π : PadicComplexInt q), π ≠ 0 → ¬ IsUnit π →
    IsAdicComplete (Ideal.span {π}) (PadicComplexInt q)

end Y
end PadicSections
