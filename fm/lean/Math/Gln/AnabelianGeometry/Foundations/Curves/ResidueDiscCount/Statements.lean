import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def ResidueDiscRootCount : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (g : Polynomial b.O) (c : b.O),
  g.map b.r ≠ 0 → (g.map b.r).rootMultiplicity (b.r c) = ((g.map b.O.subtype).roots.filter (fun z => ‖b.j (z - c.1)‖ < 1)).card

def OrderOfNormAtPoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (_b : ConstantFieldWithResidueMap l Ω κ)
  (u f : F) (E : HDiv Ω F) (z : Ω) (m : ℤ) (p q : Polynomial Ω), IsFunField Ω F → Transcendental Ω u → IsPrincipalDivisorOf f E →
  p.eval z ≠ 0 → q.eval z ≠ 0 →
  algebraMap Ω⟮u⟯ F (Algebra.norm Ω⟮u⟯ f) * Polynomial.aeval u q = (u - algebraMap Ω F z) ^ m * Polynomial.aeval u p →
  m = E.sum fun Q n => if Val Q u z then n else 0

def NormReducesToResidueNorms : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (u : F), (u = M.t ∨ u = M.t⁻¹) → ∀ a ∈ IntegralOverChart b u, ∃ g : Polynomial b.O,
  algebraMap Ω⟮u⟯ F (Algebra.norm Ω⟮u⟯ a) = g.eval₂ (ArtinSchreierPicard.up b.O) u ∧ ∃ gi : Fin M.n → Polynomial κ,
    (∀ i, algebraMap κ⟮M.red i u⟯ (M.Fb i) (Algebra.norm κ⟮M.red i u⟯ (M.red i a)) = Polynomial.aeval (M.red i u) (gi i)) ∧
    g.map b.r = ∏ i, gi i

end PadicSections.G.LocalCurveModels
