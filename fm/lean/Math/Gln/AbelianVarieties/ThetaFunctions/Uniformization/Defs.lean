import Gln.AbelianVarieties.ThetaFunctions.Galois.Restriction
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaModel.Defs

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ}

abbrev Cx (A : AbVar K) (e : Qb →+* ℂ) := AdditiveValuedPoints A (e.comp (algebraMap K Qb))

abbrev cj (A : AbVar K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : Cx A e →+ Cx A e :=
  AdditiveValuedPoints.map A (σ : ℂ →+* ℂ) (ringAut_comp_embedding_eq_of_fixed h)

structure Tr (A : AbVar K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ Cx A e) : Prop where
  dim : ThetaGeometricPoints.dim A = g
  sg : InSiegelHalfSpace₂ Ω
  ker : j.ker ≤ StandardLattice₂ g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ StandardLattice₂ g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    IsExp t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ per Ω a)

structure QuotientThetaModel (A : AbVar K) (X : Ab M e ε (Fin g)) (π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ IntegralVectors₂ _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ IntegralVectors₂ _, π (m • l) = 0
  onto : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  gal : ∀ (γ : Gal M) (σ : Gal K), σ.1 = γ.1 → ∀ a a' : RationalVectorPair (Fin g), σ • π a = π a' → X.Φ γ a = a'
  an : ∃ j, Tr A X.Ω j ∧ ∀ a, AdditiveValuedPoints.map A e rfl (π a) = j (re a)

end ThetaUniformization.UniformizationLemmas

end
