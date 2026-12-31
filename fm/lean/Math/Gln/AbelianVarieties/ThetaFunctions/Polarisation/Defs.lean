import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.Defs

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five AnalyticThetaSeries.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ ThetaGeometricPoints.AdditiveValuedPoints B (e.comp (algebraMap M Qb))} {σ : RingAut ℂ}

def Lat (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  DiscreteTopology Λ ∧ Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤

structure CartierLocalSections (Λ : AddSubgroup (Fin g → ℂ))
    (R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop) : Prop where
  ex : ∀ x, ∃ W q, x ∈ W ∧ R W q
  hol : ∀ W q, R W q → IsOpen W ∧ DifferentiableOn ℂ q W ∧ ∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0
  rel : ∀ W q W' q', R W q → R W' q' → ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c (W ∩ W') ∧
    ∀ z ∈ W ∩ W', q' z = c z • q z
  per : ∀ l ∈ Λ, ∀ W q, R W q → R ((· + l) ⁻¹' W) fun z => q (z + l)

def hf (H : Matrix (Fin g) (Fin g) ℂ) (z y : Fin g → ℂ) : ℂ := star y ⬝ᵥ H *ᵥ z

structure ContinuousMetric (Λ : AddSubgroup (Fin g → ℂ)) (R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop)
    (φ : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → (Fin g → ℂ) → ℝ) : Prop where
  cont : ∀ W q, R W q → ContinuousOn (φ W q) W
  rel : ∀ W q W' q', R W q → R W' q' → ∀ l ∈ Λ, ∀ z ∈ W, z + l ∈ W' →
    Real.exp (φ W q z) * ‖q' (z + l)‖ = Real.exp (φ W' q' (z + l)) * ‖q z‖

structure ThetaFunctionalEquation (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ)
    (ϑ : (Fin g → ℂ) → I → ℂ) : Prop where
  herm : H.IsHermitian
  diff : Differentiable ℂ ϑ
  per : ∀ l ∈ Λ, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z,
    ϑ (z + l) = (χ * Complex.exp (Real.pi * (hf H z l + hf H l l / 2))) • ϑ z

def StandardLattice₂ (g : ℕ) : AddSubgroup (V (Fin g)) := AddSubgroup.closure (Set.range lat)

def ConjugatesPointMorphism (j : V (Fin g) →+ ThetaGeometricPoints.AdditiveValuedPoints B (e.comp (algebraMap M Qb))) (σ : RingAut ℂ) (a a' : V (Fin g)) :
    Prop := ThetaGeometricPoints.specMap (σ : ℂ →+* ℂ) ≫ (j a).mor = (j a').mor

structure AdditionLaws {k T J : Type} [Field k] [AddCommGroup T] (r : ℕ) (x : T → J → k) : Prop where
  ne : ∀ a, x a ≠ 0
  law : ∀ (i i' : J) (l : Fin (r - 2) → J), ∃ P : MvPolynomial (J ⊕ J) k,
    P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, r) ∧
      ∀ a b, MvPolynomial.eval (Sum.elim (x a) (x b)) P =
        x (a + b) i * x (a - b) i' * ∏ t, x b (l t)

end TorusPolarisation.T
