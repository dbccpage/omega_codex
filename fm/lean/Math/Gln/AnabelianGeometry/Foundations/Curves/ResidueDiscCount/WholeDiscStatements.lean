import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.Statements
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def WholeDiscIdentityNormOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)
  (M : GaussModel b F), (∀ i, Algebra.IsSeparable κ⟮M.red i M.t⟯ (M.Fb i)) → ∀ (a : F) (E : HDiv Ω F)
  (E' : ∀ i, HDiv κ (M.Fb i)) (c : b.O), (∀ i, (M.V i).valuation a = 1) → IsPrincipalDivisorOf a E → (∀ i, IsPrincipalDivisorOf (M.red i a) (E' i)) →
  (E.sum fun Q m => if ∃ z : b.O, Val Q M.t z.1 ∧ b.r z = b.r c then m else 0) =
    ∑ i, (E' i).sum fun W m => if Val W (M.red i M.t) (b.r c) then m else 0

def ExistsApproximateInverseConstants : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)
  (M : GaussModel b F) (cc : Fin M.n → Ω), (∀ i, cc i ≠ 0) → ∃ β : F, β ≠ 0 ∧
  (∀ i, (M.V i).valuation (algebraMap Ω F (cc i) * β - 1) < 1) ∧ ∀ (Eb : HDiv Ω F) (c : b.O), IsPrincipalDivisorOf β Eb →
    (Eb.sum fun Q m => if ∃ z : b.O, Val Q M.t z.1 ∧ b.r z = b.r c then m else 0) = 0

end PadicSections.G.LocalCurveModels
