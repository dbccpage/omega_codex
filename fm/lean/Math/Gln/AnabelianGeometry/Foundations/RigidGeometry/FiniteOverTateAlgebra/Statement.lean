import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.CharpolyStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def FiniteOverTateAlgebra : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (k' : FinitePadicSubfield l) (x : K),
  (∀ j n, C.co x j n ∈ k'.1) → x ∈ C.A →
  ∃ (k'' : FinitePadicSubfield l) (N : ℕ) (e : Fin N → K) (c : Fin N → ℕ → ℂ_[l]) (μ : Fin N → Fin N → ℕ → ℂ_[l]),
    X.ex M.t ∈ C.A ∧ (∀ s n, c s n ∈ k''.1) ∧ (∀ s, Tendsto (c s) atTop (nhds 0)) ∧
    (∀ s s' n, μ s s' n ∈ k''.1) ∧ (∀ s s', Tendsto (μ s s') atTop (nhds 0)) ∧
    ∑ s, (∑' n, C.c (c s n) * X.ex M.t ^ n) * e s = 1 ∧
    ∀ s, x * e s = ∑ s', (∑' n, C.c (μ s s' n) * X.ex M.t ^ n) * e s'
end PadicSections.G.LocalCurveModels
