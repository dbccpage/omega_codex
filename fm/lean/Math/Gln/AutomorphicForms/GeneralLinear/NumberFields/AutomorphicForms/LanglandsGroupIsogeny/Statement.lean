import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Statement

open Matrix
open ModelCorollaries.Statement (Rep)

set_option linter.unusedVariables false
noncomputable section
namespace GeneralLinearForms.Unique

section
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
abbrev IdentityComponentCentre₂ : Subgroup G := .connectedComponentOfOne G ⊓ .centralizer (Subgroup.connectedComponentOfOne G : Set G)
abbrev Der : Subgroup G := ⁅Subgroup.connectedComponentOfOne G, Subgroup.connectedComponentOfOne G⁆.topologicalClosure
def Mx : Set (Subgroup G) := {m | Maximal (fun N : Subgroup G => IsClosed (N : Set G) ∧ N < Der G ∧ ⁅Der G, N⁆ ≤ N) m}
def CentralIsogenyKernel : Subgroup G := IdentityComponentCentre₂ G ⊓ Der G ⊓ ⨅ m ∈ Mx G, ⁅Der G, m⁆.topologicalClosure
def Lifts : Prop := ∀ (H : Subgroup G) (d : ℕ) (f : H →ₜ* unitaryGroup (Fin d) ℂ ⧸ Subgroup.center _), IsOpen (H : Set G) → ∃ ρ : Rep H d, ∀ h, QuotientGroup.mk (ρ h) = f h
end

def Isogenous {ι G G' Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [Group Γ] [TopologicalSpace Γ]
    (F : ι → G → Prop) (F' : ι → G' → Prop) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ) : Prop :=
  (CentralIsogenyKernel G = ⊥ ↔ CentralIsogenyKernel G' = ⊥) ∧ ∃ (_ : (CentralIsogenyKernel G).Normal) (_ : (CentralIsogenyKernel G').Normal) (e : G ⧸ CentralIsogenyKernel G ≃ₜ* G' ⧸ CentralIsogenyKernel G'), Adapted F F' γ γ' _ _ e ∧
    ∀ e', Adapted F F' γ γ' (CentralIsogenyKernel G) (CentralIsogenyKernel G') e' → ∃ y ∈ componentMapKernel γ, ∀ g, e' (QuotientGroup.mk g) = e (QuotientGroup.mk (y * g * y⁻¹))

def JoinIsogeny : Prop := (∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E) → ∀ M M' : Model,
  (∀ γ γ', M.IsGal γ → M'.IsGal γ' → Isogenous M.Fr M'.Fr γ γ') ∧ (Lifts M.Z → CentralIsogenyKernel M.Z.ker = ⊥) ∧ (CentralIsogenyKernel M.Z.ker = ⊥ → LanglandsGroupTheory.SameGroup M.Θ M'.Θ)

end GeneralLinearForms.Unique
