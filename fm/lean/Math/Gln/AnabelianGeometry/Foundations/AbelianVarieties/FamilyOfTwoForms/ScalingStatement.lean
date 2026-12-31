import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IntegerMultipleMorphismFamily.IntegerMultipleIsMorphism : Prop :=
  ∀ (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (C : Cv K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (m : ℤ), m ≠ 0 →
    Mor k C T π → Mor k C T (fun V => m • π V)

def IntegerMultipleMorphismFamily.ExistsScaledTwoFormFamily : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) → Find C T π (-π) →
  ∀ C' : Cv K Ω, C'.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C' → ∀ (Δ' : CoordinateDerivation₂ C') (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C' T π' →
    SumMapGenericallyInjective C' C' (k0 K k Ω) T π' (-π') → Find C' T π' (-π') →
  ∀ (ks : C.F → Ω) (ks' : C'.F → Ω), IsNonzeroBicanonicalFunctional k Δ ks → IsNonzeroBicanonicalFunctional k Δ' ks' → OrG k p h Δ T π →
    PrD k p Δ Δ' T π π' ks ks' →
    ∃ m : ℤ, m ≠ 0 ∧ ∃ U : T.M → C'.Dv × C.Dv → Submodule Ω (TensorFunctionField C' C),
      Fam p h (k0 K k Ω) Δ' Δ T (fun V => m • π' V) (fun V => m • π V) U ∧
      ∃ (a : T.M) (D : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a ∧
        K2 T (fun V => m • π' V) (fun V => m • π V) a D ∧
        ¬ DichotomyFirstCase p Δ' Δ T U a D ∧ ¬ StableTensorDifferentials p Δ' Δ D ⊆ U a D

theorem IntegerMultipleMorphismFamily.bicanonicalAuxiliaryD_of_existsScaledTwoFormFamily (hSS : CurveJacobianStatementD) (hMZ : IntegerMultipleMorphismFamily.IntegerMultipleIsMorphism) (hF : IntegerMultipleMorphismFamily.ExistsScaledTwoFormFamily) : BicanonicalAuxiliaryD := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT h8 hCz C hC hNH Δ π hM hO hFi C' hC' hNH' Δ' π' hM' hO' hFi'
    ks ks' hk hk' hOr hPr ⟨hOn, hFnt⟩
  obtain ⟨m, hm, U, hFam, a, D, hG, hK, hNl, hSt⟩ :=
    hF p K k Ω hp hU h T hT h8 hCz C hC hNH Δ π hM hO hFi C' hC' hNH' Δ' π' hM' hO' hFi' ks ks' hk hk' hOr hPr
  have hOnm : SumMapGenericallyInjective C' C (k0 K k Ω) T (fun V => m • π' V) (fun V => m • π V) := by
    intro n hn P₁ V₁ P₂ V₂ hG2 he
    refine hOn (n * m) (mul_ne_zero hn hm) P₁ V₁ P₂ V₂ hG2 ?_
    simpa only [← smul_add, mul_smul] using he
  have hFm : HasFiniteMultipleSumFibres C' C T (fun V => m • π' V) (fun V => m • π V) := by
    intro n hn x
    have := hFnt (n * m) (mul_ne_zero hn hm) x
    simpa only [← smul_add, mul_smul] using this
  have hD := hSS p K k Ω hp hU h T hT h8 hCz C' C hC'.1 hC.1 Δ' Δ _ _
    (hMZ K k Ω T C' π' m hm hM') (hMZ K k Ω T C π m hm hM) U hOnm hFm hFam
  rcases hD a D hG hK with h1 | h1
  · exact hNl h1
  · exact hSt h1

end PadicSections.G.Mv
