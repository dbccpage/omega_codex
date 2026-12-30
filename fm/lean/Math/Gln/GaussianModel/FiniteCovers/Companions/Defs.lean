import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.FiniteCovers.Rigidity.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Defs

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Motives Filter Polynomial
open Integers (HoldsForMostPlaces)

section
variable {G K : Type*} [Monoid G] [CommRing K]

def translates (f : G → K) : Submodule K (G → K) := .span K (Set.range fun g x => f (x * g))

def Obeys (f : G → K) (g : G) (Q : ℤ[X]) : Prop := ∀ x, ∑ i ∈ .range (Q.natDegree + 1), Q.coeff i * f (x * g ^ i) = 0

end

structure IsWeilPoly (r a p : ℕ) (Q : ℤ[X]) : Prop where
  monic : Q.Monic
  natDegree_le : Q.natDegree ≤ r
  nodup : (Q.aroots ℂ).Nodup
  norm_root : ∀ α ∈ Q.aroots ℂ, ‖α‖ = √p ^ a

variable {ℓ : ℕ} [Fact ℓ.Prime]

structure IsVirtual (r a : ℕ) (χ : GalQ → ℚ_[ℓ]) : Prop where
  continuous : Continuous χ
  finite : FiniteDimensional ℚ_[ℓ] (translates χ)
  unramified : ∀ᶠ p : Nat.Primes in cofinite, ∀ τ ∈ inertia p, ∀ σ, χ (σ * τ) = χ σ
  int : ∃ C : ℝ, ∀ᶠ p : Nat.Primes in cofinite, ∀ n > 0, ∃ b : ℤ, |(b : ℝ)| ≤ C * √p ^ (a * n) ∧ ∀ F, IsFrobenius p F → χ (F ^ n) = b
  poly : ∀ᶠ p : Nat.Primes in cofinite, ∃ Q, IsWeilPoly r a p Q ∧ ∀ F, IsFrobenius p F → Obeys χ F Q

def motives (ι : ℚ_[ℓ] →+* ℂ) : Submodule ℂ (GalQ → ℂ) :=
  .span ℂ {χ | ∃ (S : SlidingFunctions.System ⊥ ℓ) (U : SlidingFunctions.Motive S ι), ∀ σ, (U.ρ σ).trace = χ σ.1}

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z)

structure IsWeilFunction (E : Subfield ℝ) (r a : ℕ) (f : Z → ℝ) : Prop where
  field : NumberField E
  continuous : Continuous f
  conj (g z) : f (g * z * g⁻¹) = f z
  weight (z t) : f (z * Z.real t) = Real.exp (a / 2 * t) * f z
  finite : FiniteDimensional ℝ (translates f)
  small : ∀ᶠ p : Nat.Primes in cofinite, ∀ z, T.InClass p z → ∀ n > 0, Rigid.Small E (r * √p ^ (a * n)) (f (z ^ n))
  poly : ∀ᶠ p : Nat.Primes in cofinite, ∃ Q, IsWeilPoly r a p Q ∧ ∀ z, T.InClass p z → Obeys f z Q

structure IsResidue (ψ : Z → ℚ) (χ : GalQ → ℚ_[ℓ]) : Prop where
  continuous : Continuous χ
  finite : FiniteDimensional ℚ_[ℓ] (translates χ)
  near : ∀ ε > 0, HoldsForMostPlaces D fun ω => ‖χ (T.galois (T.θ ω)) - ψ (T.θ ω)‖ ≤ ε

end FiniteCoverTheory.FrobeniusIntegralMatrices
