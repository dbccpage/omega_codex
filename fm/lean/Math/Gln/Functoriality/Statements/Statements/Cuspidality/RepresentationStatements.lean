import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R
def BaseChangeAutEqConj : Prop := Ext fun F K _ _ _ _ _ => ∀ (σ : Gal(K/F)) (b : TransferCuspidality.Fam K),
  IsGaloisConjugate σ⁻¹ b (@bc K _ _ K _ _ (σ.toRingEquiv : K →+* K).toAlgebra b)
def INFL : Prop := AutomorphicRepComparison.AllR fun rec => All fun F _ _ => ∀ n (π : AutomorphicRepresentation.Rep F n) φ τ b l s, IsUnitaryCuspidal π → π.Rec rec φ →
  ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (φ.inf τ) b l s → ∃ (f : Form F) (τ' : F →+* ℂ), f.n = n ∧ (∀ v a, π.HasSatakeParameters v a → Sat v f.φ a) ∧
    RamanujanSelberg.HasInfinitesimalCharacter τ' f.φ (Finset.univ.val.map fun i => s i + l i / 2)
def ContragredientArithFrobenius : Prop := All fun F _ _ => ∀ n (φ : AutomorphicRepresentation.Fam F n) (ρ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ) a, Continuous ρ →
  (∀ g, (ρ' g).val = (ρ g⁻¹).valᵀ) → φ.Gal ρ → Eig φ a → OfGal ρ' a
def SymmetricPowerPoleCriterionForAll : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => SymmetricPowerPoleCriterion F rec
def GaloisComparisonForAll : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => GalCheck F rec
def CyclicMackeyCriteriaForAll : Prop := AutomorphicRepComparison.ForAllAdmissibleFields fun rec F _ _ => ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K →
  CycCrit F rec K ∧ MackeyCrit F rec K
end TransferCuspidality.R
