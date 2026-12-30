import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def IntegralAfterDenominator : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (a : F),
  X.ex a ∈ C.A → (∀ j n, ‖C.co (X.ex a) j n‖ ≤ 1) →
  ∃ d : Polynomial b.O, d.map b.r = 1 ∧ d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a ∈ IntegralOverChart b M.t
def IndependentOverTateAlgebra : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (N : ℕ) (e : Fin N → F),
  (∀ s, e s ∈ IntegralOverChart b M.t) →
  (∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, Polynomial.aeval (M.red i M.t) (p s) * M.red i (e s) = 0) → p = 0) →
  ∀ g : Fin N → ℕ → ℂ_[l], (∀ s, Tendsto (g s) atTop (nhds 0)) →
    ∑ s, (∑' n, C.c (g s n) * X.ex M.t ^ n) * X.ex (e s) = 0 → g = 0
end PadicSections.G.LocalCurveModels
