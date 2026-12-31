import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Statements
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def NormReductionWithDenominator : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)
  (M : GaussModel b F) (u : F), (u = M.t ∨ u = M.t⁻¹) → ∀ a ∈ IntegralOverChart b u, ∃ g d : Polynomial b.O, d.map b.r = 1 ∧
  algebraMap Ω⟮u⟯ F (Algebra.norm Ω⟮u⟯ a) * d.eval₂ (ArtinSchreierPicard.up b.O) u = g.eval₂ (ArtinSchreierPicard.up b.O) u ∧
  ∃ gi hi : Fin M.n → Polynomial κ, (∀ i, hi i ≠ 0 ∧
    algebraMap κ⟮M.red i u⟯ (M.Fb i) (Algebra.norm κ⟮M.red i u⟯ (M.red i a)) * Polynomial.aeval (M.red i u) (hi i) =
      Polynomial.aeval (M.red i u) (gi i)) ∧ g.map b.r * ∏ i, hi i = ∏ i, gi i

end PadicSections.G.LocalCurveModels
