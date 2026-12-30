import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.WeightTwo
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.PoissonSummation

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def G1 (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (𝔱 : Ideal (𝓞 (Fx W'))) (M : ℕ)
    (γ : Matrix (Fin 2) (Fin 2) (Fx W')) : Prop :=
  (∃ a d : 𝓞 (Fx W'), γ 0 0 = (a : Fx W') ∧ γ 1 1 = (d : Fx W') ∧ (M : 𝓞 (Fx W')) ∣ d - 1) ∧
    γ 0 1 ∈ HilbertQuasimodularForms.dual 𝔱 ∧ (∀ ξ ∈ HilbertQuasimodularForms.dual 𝔱, ∃ y : 𝓞 (Fx W'), γ 1 0 * ξ = (M : Fx W') * (y : Fx W')) ∧
    ∃ ε : (𝓞 (Fx W'))ˣ, HilbertQuasimodularForms.Pos (ε : 𝓞 (Fx W')) ∧ γ.det = ((ε : 𝓞 (Fx W')) : Fx W')

def IsGamma1CuspidalTuple (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (N : ℕ) (x : Ideal (𝓞 (Fx W')) → Qb) : Prop :=
  N ≠ 0 ∧ 4 ∣ N ∧ IsMultiplicativeSystem W' N x ∧ ∃ (M : ℕ) (𝒜 : Finset (Ideal (𝓞 (Fx W')))), M ≠ 0 ∧ IsNarrowClassRepresentatives W' 𝒜 ∧
    ∀ 𝔱 ∈ 𝒜, let h := HilbertQuasimodularForms.ev (sr W' x 0 𝔱 1)
      DifferentiableOn ℂ h (HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W')) ∧ (∃ B : ℝ, ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W'), HilbertQuasimodularForms.ph (fun _ => 2) h z ≤ B) ∧
      ∀ γ, G1 W' 𝔱 M γ → ∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct (Fx W'),
        h (HilbertQuasimodularForms.mobiusMatrixAction γ z) = (∏ τ : HilbertQuasimodularForms.T (Fx W'), HilbertQuasimodularForms.jM γ z τ ^ 2 / ((τ γ.det : ℝ) : ℂ)) * h z

def HasGamma1CuspidalTraces (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (r : W →* GL (Fin 2) ℤ_[2]) : Prop :=
  ∃ (N : ℕ) (x : Ideal (𝓞 (Fx W')) → Qb), IsGamma1CuspidalTuple W' N x ∧ IsRationalFrobeniusTrace W W' r N x

def N2c : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∀ (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')], RealQuadraticChain W W' → 2 ≤ Module.finrank ℚ (Fx W') →
    HasGamma1CuspidalTraces W W' r → ArisesFromEllipticCurve W r

def TwoAdicRepSubgroupExists : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealQuadraticChain W W' ∧
    2 ≤ Module.finrank ℚ (Fx W') ∧ HasGamma1CuspidalTraces W W' r

end RealQuadraticModularity
end G
end PadicSections
