import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Statement

open Filter Matrix
open ModelCorollaries.Statement (Rep)

set_option linter.unusedVariables false
noncomputable section
namespace GeneralLinearForms.Unique.Image

section
variable {ι G G' Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [Group Γ] [TopologicalSpace Γ] {d : ℕ}

def Primitive (ρ : Rep G d) : Prop := ∀ s : Finset (Submodule ℂ (Fin d → ℂ)), sSupIndep (s : Set (Submodule ℂ (Fin d → ℂ))) → s.sup id = ⊤ →
  (∀ g, ∀ V ∈ s, V.map (toLin' (ρ g).1) ∈ s) → ⊤ ∈ s
def LowRank (n : ℕ) : Prop := ∀ l : ℕ, l.Prime → l ^ 2 ∣ n → n < 2 * l ^ 3

variable (F : ι → G → Prop) (F' : ι → G' → Prop) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ)
def SameImage (ρ : Rep G d) (ρ' : Rep G' d) : Prop := ∃ B, (Set.range fun g => (γ g, B * ρ g * B⁻¹)) = (Set.range fun g' => (γ' g', ρ' g')) ∧
  ∀ᶠ v in cofinite, ∀ u u', F v u → F' v u' → ∃ y, B * ρ u * B⁻¹ = ρ' (y * u' * y⁻¹)

def Canonical : Prop := ∀ (d : ℕ) (ρ : Rep G d), (IrrOn Set.univ ρ → Squarefree d → CentralIsogenyKernel G ≤ componentMapKernel ρ) ∧
  (CentralIsogenyKernel G ≤ componentMapKernel ρ ∨ IrrOn Set.univ ρ ∧ (Primitive ρ ∨ LowRank d) → ∀ ρ' : Rep G' d, SameFrobeniusEigenvalues F F' (tr ρ) (tr ρ') → SameImage F F' γ γ' ρ ρ')
end

def JoinImage : Prop := (∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E) →
  ∀ (M M' : Model) γ γ', M.IsGal γ → M'.IsGal γ' → Canonical M.Fr M'.Fr γ γ'

end GeneralLinearForms.Unique.Image
