import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Primitive

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def IsLocalParameterFamily {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (Q : Fin C.g → C.CurvePlace₂) (τ : Fin C.g → C.F) : Prop :=
  ∀ j, τ j ∈ C.FunctionSubfieldOver L ∧ B.IsUnif (Q j) (τ j)

def FrobeniusBasisCoeff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (p : ℕ) (τ h : C.F) :
    Fin p → C.F :=
  if hh : ∃ a : Fin p → C.F, τ ^ p * h = ∑ i, a i ^ p * τ ^ (i : ℕ) then Classical.choose hh else 0

def ExistsLocalParameterFamily : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∃ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ

def FrobeniusCoeffVanishGeneric : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P →
    ∀ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q), Δ.dr h ∈ Δ.FormsWithBoundedPoles (p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P)) →
    ∀ (i : Fin C.g) (j : Fin p), (j : ℕ) ≠ 0 →
      FrobeniusBasisCoeff p (τ i) h j ∈ (P i).1 ∧ C.vl (P i) (FrobeniusBasisCoeff p (τ i) h j) = 0

def FrobeniusCoeffFullRank : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P →
    ∀ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q),
    (∀ (i : Fin C.g) (j : Fin p), (j : ℕ) ≠ 0 →
      FrobeniusBasisCoeff p (τ i) h j ∈ (P i).1 ∧ C.vl (P i) (FrobeniusBasisCoeff p (τ i) h j) = 0) →
    Δ.dr h = 0

theorem exactFormVanishingGeneric_of_frobeniusCoeff (hPE : ExistsLocalParameterFamily) (hA : FrobeniusCoeffVanishGeneric) (hBc : FrobeniusCoeffFullRank) : ExactFormVanishingGeneric := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ Q hQ P hP h hh hd
  obtain ⟨τ, hτ⟩ := hPE p K k Ω hp hU C hC Q hQ
  exact hBc p K k Ω hp hU C hC Δ Q hQ τ hτ P hP h hh (hA p K k Ω hp hU C hC Δ Q hQ τ hτ P hP h hh hd)

end PadicSections.G
