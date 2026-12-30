import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def RamAlgSol : Prop := ∀ (F K L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K]
  [Field L] [NumberField L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L], Group.IsSolvable (L ≃ₐ[F] L) →
  ∀ (f : Form K) (c : ℝ), (∀ τ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, ∃ m : ℤ, z.re = c + m) → f.Tempered
end CyclicBaseChange
