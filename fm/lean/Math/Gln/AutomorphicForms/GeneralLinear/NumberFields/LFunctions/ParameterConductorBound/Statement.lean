import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.GaussianModel.FormsAsCovers.Statement

open Filter Matrix
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open FormsOfAllRanks.Statement (Eigenform)
open FormsAsCovers.Statement (IsCover params)

namespace GeneralLinearForms.B

def Matches : Prop := ∀ n ≥ 1, (∀ m ≥ 1, m ≤ n → ∀ f : Eigenform m ℚ, IsCover f) →
  ∀ (L : Lin) [World L] [Large L] (Θ : Theta L) (Z : Flow) (N : Cover Θ Z), Equipped L → IsAbsolute N →
    ∀ (Λ : Labels N ℚ) (ρ : Λ.group →ₜ* unitaryGroup (Fin n) ℂ), (∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤) →
      ∃ f : Eigenform n ℚ, ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = params f v
def AllWeaklyAutomorphic : Prop := (∀ n ≥ 1, ∀ f : Eigenform n ℚ, IsCover f) →
  ∀ (L : Lin) [World L] [Large L] (Θ : Theta L), Equipped L → ∀ γ : SatakeSystemBackground.Sys ℚ, LanglandsGroupTheory.Represents Θ γ → LanglandsGroupStatements.IsWeaklyAutomorphic γ
def TheoremB : Prop := Arcs.St_converse ℚ → Matches ∧ AllWeaklyAutomorphic

end GeneralLinearForms.B
