import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section O6SbD
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)
def IsCoeffwiseContinuous (ψ : K → K) : Prop := ∀ (x : ℕ → K) (y : K) (M : ℝ), (∀ k, ‖x k‖ ≤ M) →
  (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k j n, n ≤ -(N : ℤ) → ‖L.co (x k) j n‖ ≤ ε) →
  (∀ j n, Tendsto (fun k => L.co (x k) j n) atTop (𝓝 (L.co y j n))) →
  (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ k j n, n ≤ -(N : ℤ) → ‖L.co (ψ (x k)) j n‖ ≤ ε) ∧
    ∀ j n, Tendsto (fun k => L.co (ψ (x k)) j n) atTop (𝓝 (L.co (ψ y) j n))
def DiscMonomial (j : Fin (r + 1)) (n : ℤ) : K := L.of (Pi.single j (Pi.single n 1))
end O6SbD
def ExistsDiscSubstitution : Prop := ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (K : Type) [NormedCommRing K] (L : Lr r ℂ_[l] K)
  (π : Equiv.Perm (Fin (r + 1))) (φ : ℂ_[l] →+* ℂ_[l]) (t : LaurentCoefficientFamily r ℂ_[l]),
  (∀ z, ‖φ z‖ = ‖z‖) → (∀ j i, i < 0 → t j i = 0) → (∀ j, ‖t j 0‖ < 1 ∧ ‖t j 1‖ = 1) → (∀ j i, ‖t j i‖ ≤ 1) →
  ∃ (U : Kˣ) (ζ : K →+* K), L.co U = t ∧ (∀ x, ‖ζ x‖ ≤ ‖x‖) ∧ IsCoeffwiseContinuous L ζ ∧
    ∀ x j m, HasSum (fun n : ℤ => φ (L.co x (π j) n) * L.co ((U ^ n : Kˣ) : K) j m) (L.co (ζ x) j m)
def RingHomFixingMonomialsEqId : Prop := ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (K : Type) [NormedCommRing K] (L : Lr r ℂ_[l] K) (ψ : K →+* K),
  (∀ x, ‖ψ x‖ ≤ ‖x‖) → IsCoeffwiseContinuous L ψ → (∀ s, ψ (L.c s) = L.c s) → (∀ j n, ψ (DiscMonomial L j n) = DiscMonomial L j n) → ∀ x, ψ x = x
end PadicSections.G.LocalCurveModels
