import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspidalRepresentationStatement
open NumberField Matrix Complex RamanujanSelberg
noncomputable section
namespace ArchimedeanLanglandsParameter
open AutomorphicRepresentation
def ExRep : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : Rep F n) (τ : F →+* ℂ), π.Cuspidal →
  ∃ a : Param τ n, ∀ a' : Param τ n, π.RecAt τ a' ↔ Nonempty (a.Equiv a')
def ConjInf : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : Rep F n) (τ : F →+* ℂ) (a : Param τ n),
  π.Cuspidal → π.RecAt τ a → ∀ b l u, IsOrderedWeightBasis (n := n) a b l u →
    ∀ φ ∈ π.V, HasInfinitesimalCharacter (ComplexEmbedding.conjugate τ) φ (Finset.univ.val.map fun i => u i - l i / 2)
def TrivRep : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : Rep F n) (τ : F →+* ℂ) (a : Param τ n),
  π.V = Submodule.span ℂ {1} → (∀ (x : W τ) (i : Fin n),
    a x (Pi.single i 1) = ((‖x.1.val‖ ^ ((n : ℝ) - 1 - 2 * i.val) : ℝ) : ℂ) • Pi.single i 1) → π.RecAt τ a
def ArchimedeanReciprocityForReps : Prop := Checks ∧ ArchimedeanDataExist ∧ ExRep ∧ NormRep ∧ ConjInf ∧ TrivRep ∧ ExactRep
def ArchimedeanReciprocityForForms : Prop := WellDef ∧ Exact
end ArchimedeanLanglandsParameter
end
