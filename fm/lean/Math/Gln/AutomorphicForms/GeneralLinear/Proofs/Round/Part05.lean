import Gln.AutomorphicForms.GeneralLinear.Group01.Part01
import Gln.GaussianModel.Foundations.ArtinReciprocity.Main

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Rq GaussianFoundations.Artin

section
variable {k : Type} [Field k] [NumberField k]
def sg (α : 𝓞 k) (v : Pl k) : ℂ := if ∃ x : 𝓞 k, x ^ 2 - α ∈ v.asIdeal then 1 else -1
def od (v : Pl k) (ξ : k) : ℤ := -WithZero.log (v.valuation k ξ)
def fa (α : 𝓞 k) (ξ : k) : ℂ := ∏ᶠ v : Pl k, sg α v ^ od v ξ
def Gd (α : 𝓞 k) (S : Finset (Pl k)) : Prop := ∃ n : ℕ, ∀ ξ : k, ξ ≠ 0 → Pos ξ →
  (∀ v ∈ S, v.valuation k (ξ - 1) ≤ WithZero.exp (-(n : ℤ))) → fa α ξ = 1
end

def RoundDef2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (t : Pl k → k) (n : ℤ) (B : ℝ),
  ∃ x : k, x ≠ 0 ∧ (∀ v ∈ S, v.valuation k (x - t v) ≤ WithZero.exp (-n)) ∧ ∀ φ : k →+* ℝ, B < φ x
def L_mul : Prop := ∀ (k : Type) [Field k] [NumberField k] (α : 𝓞 k) (ξ η : k), ξ ≠ 0 → η ≠ 0 → fa α (ξ * η) = fa α ξ * fa α η
def L_inter : Prop := ∀ (k : Type) [Field k] [NumberField k] (α : 𝓞 k) (S T : Finset (Pl k)), Gd α S → Gd α T → Gd α (S ∩ T)
def L_prod : Prop := ∀ (k : Type) [Field k] [NumberField k] (α β : 𝓞 k) (S : Finset (Pl k)), (∀ v ∉ S, α * β ∉ v.asIdeal) →
  Gd (α * β) S → Gd β S → Gd α S
def L_norm : Prop := ∀ (k : Type) [Field k] [NumberField k] (γ : 𝓞 k) (x y : k), fa γ (x ^ 2 - γ * y ^ 2) = 1
def L_split : Prop := ∀ (k : Type) [Field k] [NumberField k] (γ s : 𝓞 k) (S : Finset (Pl k)) (v : Pl k), 2 * γ ∉ v.asIdeal →
  s ^ 2 - γ ∈ v.asIdeal → Gd γ S → Gd γ (S.erase v)
def L_ray : Prop := ∀ (k : Type) [Field k] [NumberField k] (β : 𝓞 k), β ≠ 0 → ∃ (m : ℕ) (ψ : Ideal (𝓞 k) → ℂ),
  Ray ((2 * Ideal.absNorm (Ideal.span {β})) ^ (m + 1)) ψ ∧
  ∀ v : Pl k, Away (2 * Ideal.absNorm (Ideal.span {β})) v.asIdeal → ψ v.asIdeal = sg β v
def RoundDef1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (β : 𝓞 k) (r : ℕ) (ψ : Ideal (𝓞 k) → ℂ) (S : Finset (Pl k)), Ray r ψ →
  (∀ v : Pl k, Away r v.asIdeal → ψ v.asIdeal = sg β v) → (∀ v ∉ S, (r : 𝓞 k) ∉ v.asIdeal) → Gd β S

end GeneralLinearForms.Proofs₂.Round
