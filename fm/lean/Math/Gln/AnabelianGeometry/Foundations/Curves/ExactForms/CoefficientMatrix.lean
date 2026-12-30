import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.SpanningFamily

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (p : ℕ)

def FullCoeffValueMatrix (τ : Fin C.g → C.F) (V : Fin C.g → C.CurvePlace₂) (l : Fin C.g × Fin (p - 1) → C.F) :
    Matrix (Fin C.g × Fin p) (Fin C.g × Fin (p - 1)) Ω :=
  Matrix.of fun r m => C.vl (V r.1) (FrobeniusBasisCoeff p (τ r.1) (l m) r.2)

def LocalParameterValues (τ : Fin C.g → C.F) (V : Fin C.g → C.CurvePlace₂) : Fin C.g → Ω := fun i => C.vl (V i) (τ i)

variable {p}

def RowMinor (μ : Matrix (Fin C.g × Fin p) (Fin C.g × Fin (p - 1)) Ω)
    (σ : Fin C.g × Fin (p - 1) → Fin C.g × Fin p) : Ω :=
  (μ.submatrix σ id).det

def AdjugateAnnihilatingRows (μ : Matrix (Fin C.g × Fin p) (Fin C.g × Fin (p - 1)) Ω)
    (σ : Fin C.g × Fin (p - 1) → Fin C.g × Fin p) (T : Fin C.g → Fin C.g × Fin p) :
    Matrix (Fin C.g) (Fin C.g × Fin p) Ω :=
  RowMinor μ σ • (Matrix.of fun r ρ => if ρ = T r then (1 : Ω) else 0) -
    (μ.submatrix T id) * (μ.submatrix σ id).adjugate *
      (Matrix.of fun k ρ => if ρ = σ k then (1 : Ω) else 0)

def AnnihilatingRowsColumnBlock (μ : Matrix (Fin C.g × Fin p) (Fin C.g × Fin (p - 1)) Ω)
    (σ : Fin C.g × Fin (p - 1) → Fin C.g × Fin p) (T : Fin C.g → Fin C.g × Fin p) (z : Fin p) :
    Matrix (Fin C.g) (Fin C.g) Ω :=
  (AdjugateAnnihilatingRows μ σ T).submatrix id fun i => (i, z)

end

def GenericValueRing {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (L : IntermediateField K Ω)
    (p : ℕ) (Q P : Fin C.g → C.CurvePlace₂) : Subring Ω :=
  Subring.closure {z | ∃ i, ∃ f : C.F, f ∈ (Q i).1 ∧ f ^ p ∈ C.FunctionSubfieldOver L ∧ z = C.vl (P i) f}

def IsNonzeroMinorRowSplit {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {p : ℕ}
    (μ : Matrix (Fin C.g × Fin p) (Fin C.g × Fin (p - 1)) Ω)
    (σ : Fin C.g × Fin (p - 1) → Fin C.g × Fin p) (T : Fin C.g → Fin C.g × Fin p) : Prop :=
  Function.Injective σ ∧ Function.Injective T ∧ (∀ ρ, (∃ k, σ k = ρ) ∨ ∃ r, T r = ρ) ∧
    RowMinor μ σ ≠ 0

def FrobeniusCoeffRegularAtBase : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l → ∀ (i : Fin C.g) (j : Fin p) m,
      FrobeniusBasisCoeff p (τ i) (l m) j ∈ (Q i).1 ∧ FrobeniusBasisCoeff p (τ i) (l m) j ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω)

def PolarPartsNonzeroMinor : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l →
      ∃ σ T, IsNonzeroMinorRowSplit (FullCoeffValueMatrix p τ Q l) σ T

def SpecializesValues {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (L : IntermediateField K Ω)
    (p : ℕ) (Q P : Fin C.g → C.CurvePlace₂) (sp : Sp Ω) : Prop :=
  sp.IsSpecializationOver L ∧ ∀ i (f : C.F), f ∈ (Q i).1 → f ^ p ∈ C.FunctionSubfieldOver L → sp.SpecializesTo₂ (C.vl (P i) f) (C.vl (Q i) f)

def ExistsValueSpecialization : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∃ sp, SpecializesValues C (k0 K k Ω) p Q P sp

def ParameterMemRadical : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ l, IsRiemannRochSpanningFamily C (k0 K k Ω) p Q l → ∀ σ T,
      IsNonzeroMinorRowSplit (FullCoeffValueMatrix p τ Q l) σ T → ∀ z : Fin p, (z : ℕ) = 0 →
      ∃ s ∈ GenericValueRing C (k0 K k Ω) p Q P,
        (∀ sp, SpecializesValues C (k0 K k Ω) p Q P sp → ∃ c ≠ 0, sp.SpecializesTo₂ s c) ∧
        ∃ (M : ℕ) (b : Matrix (Fin C.g) (Fin C.g) Ω), 1 ≤ M ∧
          (∀ r t, b r t ∈ GenericValueRing C (k0 K k Ω) p Q P) ∧
          ∀ i, s * LocalParameterValues τ P i ^ M =
            (Matrix.mulVec b (Matrix.mulVec (AnnihilatingRowsColumnBlock (FullCoeffValueMatrix p τ P l) σ T z) (LocalParameterValues τ P))) i

def TruncatedTaylorExpansion : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ τ, IsLocalParameterFamily C (k0 K k Ω) Q τ →
    ∀ P, C.IsIndependentGenericPoints (k0 K k Ω) P → ∀ M : ℕ,
      ∃ ψ : GenericValueRing C (k0 K k Ω) p Q P →+* MvPolynomial (Fin C.g) Ω ⧸
          Ideal.span (Set.range fun j : Fin C.g => (MvPolynomial.X j : MvPolynomial (Fin C.g) Ω) ^ (M + 1)),
        (∀ i (h : LocalParameterValues τ P i ∈ GenericValueRing C (k0 K k Ω) p Q P),
          ψ ⟨_, h⟩ = Ideal.Quotient.mk _ (MvPolynomial.X i)) ∧
        ∀ s (h : s ∈ GenericValueRing C (k0 K k Ω) p Q P),
          (∃ sp, SpecializesValues C (k0 K k Ω) p Q P sp ∧ ∃ c ≠ 0, sp.SpecializesTo₂ s c) → IsUnit (ψ ⟨s, h⟩)

end PadicSections.G
