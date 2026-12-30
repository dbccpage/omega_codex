import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open Polynomial Filter
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.GammaMultiplicativity

variable {n : ℕ}
def PositiveRootProduct (Q : ℂ) (β : Fin n → ℂ) : ℂ := ∏ i : Fin n, ∏ j : Fin n with i < j, (1 - β i / (Q * β j))
def NegativeRootProduct (Q : ℂ) (β : Fin n → ℂ) : ℂ := ∏ i : Fin n, ∏ j : Fin n with i < j, (1 - β j / (Q * β i))
def HasConeMonomialExpansion (n : ℕ) (Ω : (Fin n → ℂ) → ℂ) (K₀ : ℂ) : Prop := ∃ (s : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ), (∀ β ∈ Tor n, Ω β = K₀ + ∑ l ∈ s, a l * ∏ i, β i ^ l i) ∧
  ∀ l ∈ s, l ≠ 0 ∧ ∑ i, l i = 0 ∧ ∀ m : ℕ, ∑ i : Fin n with m ≤ i.val, l i ≤ 0
def TorusSwapFunctionalEquation (Q : ℂ) (Ω : (Fin n → ℂ) → ℂ) : Prop := ∀ β ∈ Tor n, ∀ a b : Fin n, a.val + 1 = b.val → (1 - β a / (Q * β b)) * Ω (β ∘ Equiv.swap a b) = (1 - β b / (Q * β a)) * Ω β

def St_curve : Prop := ∀ (n : ℕ) (Ω : (Fin n → ℂ) → ℂ) (K₀ : ℂ), HasConeMonomialExpansion n Ω K₀ → (∀ β ∈ Tor n, ∀ z : ℂ, z ≠ 0 → Ω (fun i => z * β i) = Ω β) ∧
  ∀ x ∈ Tor n, ∃ R : ℂ[X], R.eval 0 = K₀ ∧ ∀ T : ℂ, T ≠ 0 → Ω (fun i => x i * T ^ (-(i.val : ℤ))) = R.eval T
def St_rev : Prop := ∀ (n : ℕ) (Q : ℂ) (Ω : (Fin n → ℂ) → ℂ), TorusSwapFunctionalEquation Q Ω → ∀ β ∈ Tor n, Ω β * NegativeRootProduct Q β = Ω (β ∘ Fin.rev) * PositiveRootProduct Q β
def LiouvilleTypeTheorem : Prop := ∀ (R R' P P' : ℂ[X]) (K₀ : ℂ), R.eval 0 = K₀ → R'.eval 0 = K₀ → P.eval 0 = 1 → P'.eval 0 = 1 → (∀ z ∈ P.roots, 1 < ‖z‖) → (∀ z ∈ P'.roots, 1 < ‖z‖) →
  (∀ T : ℂ, T ≠ 0 → R.eval T * P'.eval T⁻¹ = R'.eval T⁻¹ * P.eval T) → R = C K₀ * P
def UnitTorusZariskiDense : Prop := ∀ n : ℕ, IsZariskiDenseSet {x : Fin n → ℂ | ∀ i, ‖x i‖ = 1}
def LaurentPolynomialZariskiExt : Prop := ∀ (n : ℕ) (D : Set (Fin n → ℂ)) (f g : (Fin n → ℂ) → ℂ), IsZariskiDenseSet D → D ⊆ Tor n → LPf f → LPf g → (∀ β ∈ D, f β = g β) → ∀ β ∈ Tor n, f β = g β
def PositiveRootProductIsLaurent : Prop := ∀ (n : ℕ) (Q K₀ : ℂ), LPf fun β : Fin n → ℂ => K₀ * PositiveRootProduct Q β
def CasselmanShalikaUnitTorus : Prop := ∀ (n : ℕ) (Q : ℝ) (Ω : (Fin n → ℂ) → ℂ) (K₀ : ℂ), 1 < Q → HasConeMonomialExpansion n Ω K₀ → TorusSwapFunctionalEquation Q Ω → ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ = 1) → Ω x = K₀ * PositiveRootProduct Q x
def CasselmanShalikaTorus : Prop := ∀ (n : ℕ) (Q : ℝ) (Ω : (Fin n → ℂ) → ℂ) (K₀ : ℂ), 1 < Q → LPf Ω → HasConeMonomialExpansion n Ω K₀ → TorusSwapFunctionalEquation Q Ω → ∀ β ∈ Tor n, Ω β = K₀ * PositiveRootProduct Q β

end GeneralLinearForms.SphericalVectors
