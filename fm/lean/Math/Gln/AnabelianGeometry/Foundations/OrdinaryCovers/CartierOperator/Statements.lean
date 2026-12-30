import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.Statements

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

def OCaInPlaceL (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∃ (V : HPlace k F) (t : F), IsUnif V t

def OCaInPlace (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → OCaInPlaceL k F

def ValueZPowUniformizerOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n

def ValueZPowUniformizer (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → ValueZPowUniformizerOn k F

def FrobeniusUniformizerPowersSpanOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, ∃ g : Fin q → F, h = ∑ j : Fin q, g j ^ q * t ^ (j : ℕ)

def FrobeniusUniformizerPowersSpan (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FrobeniusUniformizerPowersSpanOn q k F

def ConstantValueOneOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (c : k), c ≠ 0 → V.1.valuation (algebraMap k F c) = 1

def ConstantValueOne (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → ConstantValueOneOn k F

def InfiniteOrderEqZeroOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, (∀ n : ℕ, V.1.valuation h ≤ V.1.valuation t ^ n) → h = 0

def InfiniteOrderEqZero (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → InfiniteOrderEqZeroOn k F

def FrobeniusTermOrderGeOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ (g : Fin q → F) (n : ℤ), V.1.valuation (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) ≤ V.1.valuation t ^ n →
    ∀ j : Fin q, V.1.valuation (g j ^ q * t ^ (j : ℕ)) ≤ V.1.valuation t ^ n

def FrobeniusTermOrderGe (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FrobeniusTermOrderGeOn q k F

def FrobeniusCoeffUniqueOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ g g' : Fin q → F,
    ∑ j : Fin q, g j ^ q * t ^ (j : ℕ) = ∑ j : Fin q, g' j ^ q * t ^ (j : ℕ) → g = g'

def FrobeniusCoeffUnique (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FrobeniusCoeffUniqueOn q k F

def FormsSpannedByDUniformizerOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t

def FormsSpannedByDUniformizer (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FormsSpannedByDUniformizerOn k F

def DUniformizerNeZeroOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → dd (k := k) t ≠ 0

def DUniformizerNeZero (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DUniformizerNeZeroOn k F

def CartierTopCoeffFormulaOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ (t : F) (g : Fin q → F) (j : Fin q), (j : ℕ) = q - 1 →
    C ((∑ i : Fin q, g i ^ q * t ^ (i : ℕ)) • dd (k := k) t) = g j • dd (k := k) t

def CartierTopCoeffFormula (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierTopCoeffFormulaOn q k F

def CartierExistsOfUniformizerOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∃ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C

def CartierExistsOfUniformizer (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierExistsOfUniformizerOn q k F

def CartierDividesOrderOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ (V : HPlace k F) (t : F), IsUnif V t →
    ∀ (h : F) (n m : ℤ), (q : ℤ) * m ≤ n → V.1.valuation h ≤ V.1.valuation t ^ n →
    ∃ h' : F, C (h • dd (k := k) t) = h' • dd (k := k) t ∧ V.1.valuation h' ≤ V.1.valuation t ^ m

def CartierDividesOrder (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierDividesOrderOn q k F

def DerivIntegralOfIntegralOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ h : F, V.1.valuation h ≤ 1 →
    ∃ h' : F, dd (k := k) h = h' • dd (k := k) t ∧ V.1.valuation h' ≤ 1

def DerivIntegralOfIntegral (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DerivIntegralOfIntegralOn k F

def LocalExpansionUniqueOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ (h : F) (a b : ℕ → k), IsSer V t h a → IsSer V t h b → a = b

def LocalExpansionUnique (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → LocalExpansionUniqueOn k F

def FormEqZeroOfCoeffsOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ (ω : KaehlerDifferential k F) (a : ℕ → k), IsFormSer V t ω a → (∀ i, a i = 0) → ω = 0

def FormEqZeroOfCoeffs (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → FormEqZeroOfCoeffsOn k F

def CartierExpansionExistsOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ (V : HPlace k F) (t : F), IsUnif V t →
    ∀ (ω : KaehlerDifferential k F) (a : ℕ → k), IsFormSer V t ω a →
    ∃ b : ℕ → k, IsFormSer V t (C ω) b ∧ ∀ i, b i ^ q = a (q * (i + 1) - 1)

def CartierExpansionExists (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierExpansionExistsOn q k F

def QthPowerOfDEqZeroOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t → ∀ f : F, dd (k := k) f = 0 → ∃ u : F, f = u ^ q

def QthPowerOfDEqZero (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → QthPowerOfDEqZeroOn q k F

def CartierFixesDlogOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ f : F, f ≠ 0 → C (dlog (k := k) f) = dlog (k := k) f

def CartierFixesDlog (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierFixesDlogOn q k F

def DlogProdZPowOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (s : ℕ) (f : Fin s → F) (n : Fin s → ℤ), (∀ i, f i ≠ 0) →
    dlog (k := k) (∏ i, f i ^ n i) = ∑ i, n i • dlog (k := k) (f i)

def DlogProdZPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DlogProdZPowOn k F

def DivisorOfQthRootOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (u : F) (D : HDiv k F), u ≠ 0 → IsDivOf k F (u ^ q) (q • D) → IsDivOf k F u D

def DivisorOfQthRoot (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DivisorOfQthRootOn q k F

def DivisorProdZPowOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (s : ℕ) (f : Fin s → F) (D : Fin s → HDiv k F) (n : Fin s → ℤ),
    (∀ i, f i ≠ 0 ∧ IsDivOf k F (f i) (D i)) → IsDivOf k F (∏ i, f i ^ n i) (∑ i, n i • D i)

def DivisorProdZPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → DivisorProdZPowOn k F

def BoundedPoleFormsMulOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (f : F) (D : HDiv k F) (l e j : ℕ), f ≠ 0 → IsDivOf k F f (l • D) →
    ∀ η ∈ BoundedPoleForms k F ((j : ℤ) • D), (f ^ e)⁻¹ • η ∈ BoundedPoleForms k F (((j + e * l : ℕ) : ℤ) • D)

def BoundedPoleFormsMul (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → BoundedPoleFormsMulOn k F

def BoundedPoleFormsSpanEqOn (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ (E : HDiv k F) (ω : KaehlerDifferential k F), ω ∈ BoundedPoleForms k F E ↔ FormIn E ω

def BoundedPoleFormsSpanEq (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → BoundedPoleFormsSpanEqOn k F

def CartierMapsBoundedPolesOn (q : ℕ) (k F : Type u) [Field k] [Field F] [Algebra k F] : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C → ∀ (D : HDiv k F),
    ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • D), C ω ∈ BoundedPoleForms k F D

def CartierMapsBoundedPoles (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F → CartierMapsBoundedPolesOn q k F

def FormPullbackInjPrimeDeg (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, l.Prime → l ≠ q → Module.finrank F E = l →
      Function.Injective (pull (k := k) (F := F) E)

def CartierCommPullback (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ (CF : KaehlerDifferential k F →+ KaehlerDifferential k F)
      (CE : KaehlerDifferential k E →+ KaehlerDifferential k E), IsCartier q CF → IsCartier q CE →
      ∀ ω : KaehlerDifferential k F, CE (pull E ω) = pull E (CF ω)

def CyclicCoverFormsIndepPrime (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, l.Prime → l ≠ q → ∀ c : CycCov (k := k) (F := F) l E,
      ∀ θ : ℕ → KaehlerDifferential k F,
        ∑ i ∈ Finset.range l, c.y ^ i • pull E (θ i) = 0 → ∀ i, i < l → θ i = 0

def NewFormDecomposition (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, ∀ c : CycCov (k := k) (F := F) l E, ∀ ω ∈ c.new,
      ∃ η : ℕ → KaehlerDifferential k F, (∀ j : ℕ, FormIn ((j : ℤ) • c.D) (η j)) ∧
        ω = ∑ j ∈ Finset.Ioo 0 l, c.y ^ j • pull E (η j)

def CartierIndexExists (q : ℕ) : Prop :=
  q.Prime → ∀ l : ℕ, l.Prime → l ≠ q →
    (∀ j : ℕ, 0 < j → j < l → ∃ j' e : ℕ, 0 < j' ∧ j' < l ∧ q * j' = j + e * l) ∧
    ∀ j₁ j₂ e₁ e₂ j' : ℕ, j₁ < l → j₂ < l → q * j' = j₁ + e₁ * l → q * j' = j₂ + e₂ * l → j₁ = j₂

def FrobeniusFixedPrimeField₂ (q : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k q], q.Prime → ∀ c : k, c ^ q = c → ∃ n : ℕ, n < q ∧ c = (n : k)

end Z
end PadicSections
