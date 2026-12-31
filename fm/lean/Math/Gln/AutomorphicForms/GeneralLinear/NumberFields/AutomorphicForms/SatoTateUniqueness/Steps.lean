import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Statement02
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps

open Filter Matrix Function
open ModelCorollaries.Statement (Rep)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace GeneralLinearForms.Unique.Image

abbrev DerivedGroupCentre (G : Cpt) : Subgroup G := IdentityComponentCentre₂ G ⊓ Der G
def Occurs {G : Cpt} (e : ℕ) (χ : CircleCharacters (DerivedGroupCentre G)) : Prop := ∃ τ : Rep (Der G) e, ∀ (a : DerivedGroupCentre G) (x : Der G), x.1 = a.1 → (τ x).1 = (χ a : ℂ) • 1
def Permuted {G : Cpt} [(DerivedGroupCentre G).Normal] (O : Finset (CircleCharacters (DerivedGroupCentre G))) : Prop := ∀ χ ∈ O, Continuous χ ∧ ∀ g, act g χ ∈ O
def Scal {e : ℕ} (N : Subgroup (unitaryGroup (Fin e) ℂ)) (a : ℕ) : Prop := ∀ x ∈ ⁅N, N⁆.topologicalClosure, ∀ ζ : ℂ, x.1 = ζ • 1 → ζ ^ a = 1

def St_two : Prop := ∀ (e : ℕ) (N₁ N₂ : Subgroup (unitaryGroup (Fin e) ℂ)), (∀ x ∈ N₁, ∀ y ∈ N₂, Commute x y) →
  IrrOn {x | x ∈ N₁ ∨ x ∈ N₂} (ContinuousMonoidHom.id (unitaryGroup (Fin e) ℂ)) → ∃ a b, e = a * b ∧ Scal N₁ a ∧ Scal N₂ b
def St_square : Prop := ∀ (G : Cpt) (e l : ℕ) (τ : Rep (Der G) e) (z : Der G) (ζ : ℂ), IrrOn Set.univ τ → z.1 ∈ CentralIsogenyKernel G → (τ z).1 = ζ • 1 →
  l.Prime → IsPrimitiveRoot ζ l → l ^ 2 ∣ e
def St_order : Prop := ∀ e : ℕ, 0 < e → ∃ e₁ e₂, e = e₁ * e₂ ∧ e₁.Coprime e₂ ∧ (∀ l : ℕ, l.Prime → l ∣ e₂ → l ^ 2 ∣ e) ∧
  ∀ (G : Cpt) (χ : CircleCharacters (DerivedGroupCentre G)), Occurs e χ → χ ^ e = 1 ∧ ∀ a : DerivedGroupCentre G, a.1 ∈ CentralIsogenyKernel G → χ a ^ e₂ = 1
def St_eig : Prop := ∀ (G : Cpt) [(DerivedGroupCentre G).Normal] (d : ℕ) (ρ : Rep G d), IrrOn Set.univ ρ → ∃ (O : Finset (CircleCharacters (DerivedGroupCentre G))) (e : ℕ),
  O.card * e = d ∧ Permuted O ∧ (∀ χ ∈ O, Occurs e χ) ∧ (∀ a : DerivedGroupCentre G, (∀ χ ∈ O, χ a = 1) → ρ a.1 = 1) ∧ (Primitive ρ → O.card = 1)
def St_sylow : Prop := ∀ (G : Cpt) [(DerivedGroupCentre G).Normal] (O : Finset (CircleCharacters (DerivedGroupCentre G))) (k : ℕ), Hilbert G → Permuted O → 0 < k → (∀ χ ∈ O, χ ^ k = 1) →
  (∀ l : ℕ, l.Prime → l ∣ k → O.card < 2 * l) → Good (Subgroup.closure (O : Set (CircleCharacters (DerivedGroupCentre G))))
def St_mix : Prop := ∀ (G : Cpt) (A : Subgroup G) [A.Normal] (X₁ X₂ : Subgroup (CircleCharacters A)) (e₁ e₂ : ℕ), e₁.Coprime e₂ → Good X₁ → Good X₂ →
  ∃ X : Subgroup (CircleCharacters A), Good X ∧ ∀ χ, χ ^ (e₁ * e₂) = 1 → χ ^ e₂ ∈ X₁ → χ ^ e₁ ∈ X₂ → χ ∈ X
def St_good : Prop := ∀ (G : Cpt) [(DerivedGroupCentre G).Normal] (d : ℕ) (ρ : Rep G d), IrrOn Set.univ ρ → (Squarefree d → CentralIsogenyKernel G ≤ componentMapKernel ρ) ∧
  (Hilbert G → Primitive ρ ∨ LowRank d → ∃ X : Subgroup (CircleCharacters (DerivedGroupCentre G)), Good X ∧ ann X ≤ componentMapKernel ρ)
def St_conj : Prop := ForStrong fun G G' _ γ γ' S => ∀ Φ Q (A : Subgroup G) (d : ℕ) (ρ : Rep G d) (ρ' : Rep G' d), Aligned γ γ' S Φ → Upto S Φ Q A → A ≤ componentMapKernel ρ →
  AgreeOnRelated S (tr ρ) (tr ρ') → ∃ B, (Set.range fun g => (γ g, B * ρ g * B⁻¹)) = (Set.range fun g' => (γ' g', ρ' g')) ∧ ∀ g, ∃ g', S g g' ∧ B * ρ g * B⁻¹ = ρ' g'
def St_canon : Prop := ∀ (ι : Type) (G G' Γ : Cpt) (F : ι → G → Prop) (F' : ι → G' → Prop) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ), Generic Γ → Same F F' γ γ' →
  Types G → Hilbert G → Canonical F F' γ γ'

end GeneralLinearForms.Unique.Image
