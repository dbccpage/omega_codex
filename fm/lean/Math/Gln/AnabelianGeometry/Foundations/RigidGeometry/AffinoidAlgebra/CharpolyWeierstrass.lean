import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def AffinoidCharpolyRelation : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (k' : FinitePadicSubfield l) (x : K),
  (∀ j n, C.co x j n ∈ k'.1) → x ∈ C.A →
  ∃ (w : F) (g : Polynomial K) (m : ℕ), w ≠ 0 ∧ X.ex w ∈ C.A ∧ (∃ N : ℕ, ∀ j n, n < -(N : ℤ) → C.co (X.ex w) j n = 0) ∧
    (∀ i, g.coeff i ∈ C.A) ∧ x ^ m * (X.ex w + x * g.eval x) = 0
end PadicSections.G.LocalCurveModels
