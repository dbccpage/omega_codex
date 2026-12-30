import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def PlacesDiscrete : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ → ∀ f : C.F, f ≠ 0 → ∃ n : ℤ, V.1.valuation f = V.1.valuation τ ^ n

def PBasisOfNotPthPower : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ τ : C.F, (¬ ∃ e : C.F, τ = e ^ p) → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ)

def DerivationUnitAlmostAllPlaces : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (t₀ : C.F) (dr : Derivation Ω C.F C.F), t₀ ∈ C.F₀ → dr t₀ = 1 →
    Set.Finite {V : C.CurvePlace₂ | ∃ τ : C.F, B.IsUnif V τ ∧ V.1.valuation (dr τ) ≠ 1}

end PadicSections.G
