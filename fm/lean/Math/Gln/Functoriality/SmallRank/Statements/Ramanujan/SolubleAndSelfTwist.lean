import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
open NumberField Filter
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def AllSol (P : ∀ (K : Type) [Field K] [NumberField K], Prop) : Prop :=
  ∀ (F K L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K]
    [Field L] [NumberField L] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L],
    Group.IsSolvable (L ≃ₐ[F] L) → P K
def RamanujanLowRankSolubleSubfield : Prop := AllSol fun K _ _ => ∀ f : Form K, f.n ≤ 6 ∨ (f.n = 7 ∧ EssSelfDual f) → f.Tempered
def RamTwist : Prop := AllSol fun K _ _ => ∀ f : Form K, f.n ≤ 12 → Dihedral f → f.Tempered
def BoundEven : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, 8 ≤ f.n → Even f.n → ∀ v a, Sat v f.φ a → ∀ z ∈ a,
  ‖z‖ ≤ q v ^ (1 / 2 - 1 / ((f.n : ℝ) - 2))
end CyclicBaseChange
