import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def NoExactFormProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
    ∀ a : T.M, T.Gen C.g (k0 K k Ω) a → Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • (i a : C.Dv)))

def PolynomialMatrixProperty : Prop :=
  ∀ (k : Type) [Field k] (g M : ℕ) (c : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) k)),
    (∀ r, c.mulVec (fun j => MvPolynomial.X j) r - MvPolynomial.X r ^ M ∈
      Ideal.span (Set.range fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1))) →
    c.det - ∏ r, (MvPolynomial.X r : MvPolynomial (Fin g) k) ^ (M - 1) ∈
      Ideal.span (Set.range fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M)

end PadicSections.G.Mv
