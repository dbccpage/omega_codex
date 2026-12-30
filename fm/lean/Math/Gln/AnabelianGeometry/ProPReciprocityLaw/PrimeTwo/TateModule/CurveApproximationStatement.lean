import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GeometricStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate
open AnabelianReciprocityLaw AnabelianReciprocityLaw.DeRham

def Approximation : Prop :=
  ∀ (p N : ℕ) [Fact p.Prime] (τ : LocalRep p N), IsCurveRep N τ → ∃ G, IsRep G τ ∧
    ∀ ε : ℝ, 0 < ε → ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]) (e : AlgebraicClosure L →+* PadicAlgCl p),
      IsCurveHomology ρ ∧ ∀ g ∈ G, ∃ σ : GaloisGroup L, (∀ x, e (σ x) = g (e x)) ∧
        ∀ i j, ‖(ρ σ).val i j - τ g i j‖ < ε

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
