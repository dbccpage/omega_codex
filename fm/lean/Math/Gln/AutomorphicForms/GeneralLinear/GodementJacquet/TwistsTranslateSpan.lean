import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HarishChandraFunction
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.CapelliOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def Tr {k : Type} [Field k] [NumberField k] {n : ℕ} (v : Pl k) (φ : G k n → ℂ) : Submodule ℂ (G k n → ℂ) :=
  Submodule.span ℂ (Set.range fun h g => φ (g * finitePlaceEmbedding v h))

def DetTwistInfinitesimalCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (φ : G k n → ℂ) (c : ℂ) τ l, HasInfinitesimalCharacter τ φ l → HasInfinitesimalCharacter τ (fun g => φ g * exp (c * lnd g)) (l.map (· + c))
def TranslateSpanCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] (f : Form k) v M, IsModulus₂ Set.univ M → Lev Set.univ M f.φ → ∀ u ∈ Tr v f.φ, (u ≠ 0 → IsCuspForm u) ∧
  (∃ M', IsModulus₂ Set.univ M' ∧ Lev Set.univ M' u) ∧ ∀ w ≠ v, ∀ a, Sat w f.φ a → Sat w u a

end GeneralLinearForms.GodementJacquet
