import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialMap

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Five
variable {K F : Fld}

structure Chart (X : AbVar K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ AdditiveValuedPoints X σ, IsExp t u

def ExpExists : Prop := ∀ (K : Fld) (X : AbVar K), Nonempty (Chart X)

def ExpLattice : Prop :=
  ∀ (K : Fld) (X : AbVar K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ AdditiveValuedPoints X σ), IsExp t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def TorsionCount : Prop :=
  ∀ (K : Fld) (X : AbVar K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := AdditiveValuedPoints X i) n).ker = n ^ (2 * dim X)

end ThetaGeometricPoints
