import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Statement
import Gln.GaussianModel.FiniteCovers.Main

open LanglandsGroupTheory

namespace GeneralLinearForms.Unique

def PartOne : Prop := Nonempty Model ∧ ∀ (E : Type) [Field E] [NumberField E], (∀ M : Model, Nonempty (Labels M.N E)) ∧
  ∀ (M M' : Model) (Λ : Labels M.N E) (Λ' : Labels M'.N E), SameClasses (M.IsFrobeniusPhase Λ) (M'.IsFrobeniusPhase Λ')

def Result : Prop := PartOne ∧ (∀ M : Model, ∃ γ, M.IsGal γ) ∧ ∀ (M M' : Model) γ γ', M.IsGal γ → M'.IsGal γ' → Same M.Fr M'.Fr γ γ'

theorem nonempty_model : Nonempty Model := by
  obtain ⟨L, _, _, ⟨Θ⟩, e⟩ := FiniteCoverTheory.Main.setting.world
  obtain ⟨Z, N, a⟩ := FiniteCoverTheory.Main.setting.closure Θ
  exact ⟨⟨L, Θ, Z, N, e, a⟩⟩

theorem partOne_of (c : ∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E)
    (h : ∀ (M M' : Model) (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E → ∀ (Λ : Labels M.N E) (Λ' : Labels M'.N E), SameClasses (M.IsFrobeniusPhase Λ) (M'.IsFrobeniusPhase Λ')) : PartOne :=
  ⟨nonempty_model, fun E _ _ => ⟨fun M => ((c E).4 M.L M.Θ M.Z M.N M.equipped M.absolute).1, fun M M' => h M M' E (c E)⟩⟩

theorem result_of (c : ∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E) (h : JoinUnique) : Result :=
  ⟨partOne_of c fun M M' => (h M M').2.1, fun M => (h M M).1, fun M M' => (h M M').2.2 (c ℚ)⟩

end GeneralLinearForms.Unique
