import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

def FixedFieldValuationFact1 : Prop := Par tt
def FixedFieldValuationFact2 : Prop := ∀ c : Qb, (c : RatFuncClosure₂) ∈ IntegralOverRatPolynomial
def FixedFieldValuationFact3 : Prop := ∀ a : RatFuncAbsoluteGaloisGroup, ∀ w ∈ IntegralOverRatPolynomial, a w ∈ IntegralOverRatPolynomial
def FixedFieldValuationFact4 : Prop := ∀ w : RatFuncClosure₂, ∃ v ∈ IntegralOverRatPolynomial, ∃ d : ℚ[X], d ≠ 0 ∧ w * aeval tt d = v
def FixedFieldValuationFact5 : Prop := ∀ (h : Qb[X]) (u : RatFuncClosure₂), 0 < h.natDegree → aeval u h = tt → Par u
def FixedFieldValuationFact6 : Prop := ∀ j : Qb →+* ℂ, Set.range j = kk ∧ ∃ J : RatFuncClosure₂ →+* ℂ, IsRingMapOverConstants j J
def FixedFieldValuationFact7 : Prop := ∀ σ : Qb ≃ₐ[ℚ] Qb, ∃ a : RatFuncAbsoluteGaloisGroup, ∀ c : Qb, a c = σ c
def AV8 : Prop := ∀ (J : RatFuncClosure₂ →+* ℂ) (u : RatFuncClosure₂), Par u → J u ∉ kk
def FixedFieldValuationFact9 : Prop := ∀ (J : RatFuncClosure₂ →+* ℂ) (u : RatFuncClosure₂), Par u → ∀ (q : ℂ[X][X]) (z : ℂ), q.Monic → BivariateSubfieldCondition kk q →
  q.evalEval (J u) z = 0 → ∃ w ∈ IntegralOverRatPolynomial, J w = z
def FixedFieldValuationTenth : Prop := ∀ J J' : RatFuncClosure₂ →+* ℂ, J' tt = J tt → ∃ a : RatFuncAbsoluteGaloisGroup, ∀ w, J' w = J (a w)

def TransitivityLemmaFirst : Prop := CompactSpace GeometricGaloisGroup₂
def TransitivityLemmaSecond : Prop := ∀ L, IsClosed (Dec L)
def RingHomsConjugateOfAgree : Prop := ∀ (j : Qb →+* ℂ) (L L1 : RatFuncClosure₂ → ℂ) (u : RatFuncClosure₂), IsRingMapOverConstants j L → IsRingMapOverConstants j L1 → u ∈ IntegralOverRatPolynomial →
  tt ∈ Algebra.adjoin Qb {u} → (∃ c : Qb, L u = j c) → L1 u = L u →
  ∃ h : GeometricGaloisGroup₂, h.1 u = u ∧ ∀ w ∈ IntegralOverRatPolynomial, L1 w = L (h.1 w)
def TransitivityLemmaFourth : Prop := ∀ (b : Qb) (N : ℕ) (u : RatFuncClosure₂) (z : Qb), 0 < N → b + u ^ N = tt → z ^ N = 1 →
  ∃ a : GeometricGaloisGroup₂, a.1 u = z * u

def ValuationLemmaFirst : Prop := ∀ b : Qb, ∃ V, Geo V ∧ V.valuation (tt - b) < 1
def ValuationLemmaSecond : Prop := ∀ V, Geo V → tt ∈ V → V = ⊤ ∨ ∃ b : Qb, V.valuation (tt - b) < 1
def ResidueFieldAtPointEqAlgClosure : Prop := ∀ V (b : Qb), Geo V → V.valuation (tt - b) < 1 → ∀ v ∈ V,
  ∃ c : Qb, V.valuation (v - c) < 1
def ValuationLemmaFourth : Prop := ∀ V, Geo V → tt ∈ V → ∀ w ∈ IntegralOverRatPolynomial, w ∈ V
def ValuationRingUnitDenominator : Prop := ∀ V, Geo V → tt ∈ V → ∀ v ∈ V, ∃ s ∈ IntegralOverRatPolynomial, V.valuation s = 1 ∧ s * v ∈ IntegralOverRatPolynomial

def ConjugacyLemmaFirst : Prop := InertiaOutsideCusps.Normal
def FixedFieldLemmaFirst : Prop := ∀ (h : Qb[X]) (w : RatFuncClosure₂) (V : ValuationSubring RatFuncClosure₂) (a : GeometricGaloisGroup₂), aeval w h = tt →
  (∀ z, (derivative h).eval z = 0 → h.eval z = 0 ∨ h.eval z = 1) → Geo V → V.valuation tt = 1 →
  V.valuation (1 - tt) = 1 → a ∈ Ine V → a.1 w = w
def FixedElementQuotientFact1 : Prop := ∀ (h : Qb[X]) (w v : RatFuncClosure₂), aeval w h = tt → (∀ g : GeometricGaloisGroup₂, g.1 w = w → g.1 v = v) →
  v ∈ IntermediateField.adjoin Qb {w}
def FixedElementQuotientFact2 : Prop := ∀ (h : Qb[X]) (w v : RatFuncClosure₂), aeval w h = tt → v ∈ IntermediateField.adjoin Qb {w} →
  v ∈ IntegralOverRatPolynomial → ∃ q : Qb[X], aeval w q = v

example : AV ↔ FixedFieldValuationFact1 ∧ FixedFieldValuationFact2 ∧ FixedFieldValuationFact3 ∧ FixedFieldValuationFact4 ∧ FixedFieldValuationFact5 ∧ FixedFieldValuationFact6 ∧ FixedFieldValuationFact7 ∧ ∀ (J : RatFuncClosure₂ →+* ℂ) (u : RatFuncClosure₂), Par u → J u ∉ kk ∧
    (∀ (q : ℂ[X][X]) (z : ℂ), q.Monic → BivariateSubfieldCondition kk q → q.evalEval (J u) z = 0 → ∃ w ∈ IntegralOverRatPolynomial, J w = z) ∧
    ∀ J' : RatFuncClosure₂ →+* ℂ, J' tt = J tt → ∃ a : RatFuncAbsoluteGaloisGroup, ∀ w, J' w = J (a w) := Iff.rfl

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
