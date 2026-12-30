import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Reduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def ChordFunctionFactorisation : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (xs : ℤ → IntegerSubring₃ k) (x y : E.K),
    (∀ i, ‖xs i‖ ≤ 1) → xs (-2) = 1 → (∀ i < -2, xs i = 0) →
    (∀ i, E.C.co x 0 i = (xs i : ℂ_[l]) ∧ E.C.co y 0 i = -((xs (i + 1) : ℂ_[l]))) →
    x ∈ E.C.A → y ∈ E.C.A → y ^ 2 = x * (x - 1) * (x - E.C.c E.la.1) →
    ∀ x₀ y₀ x₁ y₁ : ℂ_[l], ‖x₀‖ ≤ 1 → ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → x₁ ≠ x₀ →
    ∃ w xq yq : ℂ_[l], w ≠ 0 ∧ ‖w‖ < 1 ∧
      E.C.toCe.cl (ep E.toSv x y x₀ y₀ x₁ y₁) = E.C.toCe.cl (E.C.pt 0 w) ∧
      yq ^ 2 = xq * (xq - 1) * (xq - E.la.1) ∧ xq = -w * yq ∧ 1 < ‖xq‖ ∧
      (xq - x₀) * (y₁ + y₀) = (x₁ - x₀) * (yq + y₀)

end PadicSections.G.LocalCurveModels
