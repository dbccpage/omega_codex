import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} (Φ : Raw K₀ n g)

structure Spec (l : ℕ) [Fact l.Prime] {U : Type} (Γ : Subring ((U → ℂ) × ℂ)) (τ : U → Fin n → ℂ) (s : Fin n → ℂ) (γ : Mx g ℤ_[l]) : Prop where
  mem : (∀ u, τ u ∈ Φ.T) ∧ s ∈ Φ.T
  reg : ∀ G : Fn n, (fun t : Φ.T => G t) ∈ RegK Φ K₀ → (fun u => G (τ u), G s) ∈ Γ
  tor : ∀ (a : ℕ) (m m' : Fin (g + g) → ℤ),
    (fun i => (m' i : ZMod (l ^ a))) = γ.map (PadicInt.toZModPow a) *ᵥ (fun i => (m i : ZMod (l ^ a))) →
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ i, (fun u => Φ.Y (l ^ a) m i (τ u), ζ * Φ.Y (l ^ a) m' i s) ∈ Γ
def IsogenyPeriodMatrix (τ τ' : Fin n → ℂ) (φ : Mx g ℤ) : Mx g ℂ := Φ.per τ' * φ.map ((↑) : ℤ → ℂ) * (Φ.per τ)⁻¹
def LemC : Prop := AllB fun {K₀ n g} Φ _ l _ => ∀ τ₀ ∈ Φ.T, ∀ μ : ℕ, μ ≠ 0 → ∃ (Δ : Fn n) (ν : ℕ), (fun t : Φ.T => Δ t) ∈ LG.LevelRing Φ K₀ (l ^ ν) ∧ Δ τ₀ ≠ 0 ∧
  ∀ (φ : Mx g ℤ) (U : Type) (Γ : Subring ((U → ℂ) × ℂ)) (τ τ' : U → Fin n → ℂ) s s' (γ γ' : Mx g ℤ_[l]) (χ : ℤ_[l]) (M : Mx g ℂ),
    φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g → (∀ c, (0, c) ∈ Γ → c = 0) → Spec Φ l Γ τ s γ → Spec Φ l Γ τ' s' γ' →
    (∀ u, Hom Φ (τ u) (τ' u) φ ∧ Δ (τ u) ≠ 0) → (∃ c, (fun u => (Δ (τ u))⁻¹, c) ∈ Γ) → (∀ i j, (fun u => IsogenyPeriodMatrix Φ (τ u) (τ' u) φ i j, M i j) ∈ Γ) →
    IsUnit γ → γᵀ * StandardAlternatingMatrix₂ _ g * γ = χ • StandardAlternatingMatrix₂ _ g → γ'ᵀ * StandardAlternatingMatrix₂ _ g * γ' = χ • StandardAlternatingMatrix₂ _ g →
    ∃ φ₁ : Mx g ℤ, φ₁.map ((↑) : ℤ → ℤ_[l]) * γ = γ' * φ.map ((↑) : ℤ → ℤ_[l]) ∧ φ₁ᵀ * StandardAlternatingMatrix₂ ℤ g * φ₁ = μ • StandardAlternatingMatrix₂ ℤ g ∧ Hom Φ s s' φ₁ ∧ M = IsogenyPeriodMatrix Φ s s' φ₁
def LemW : Prop := AllB fun {K₀ n g} Φ _ l _ => ∀ w ∈ Φ.T, ∀ μ : ℕ, μ ≠ 0 → ∃ (ν : ℕ) (Δ : Fn n), (fun t : Φ.T => Δ t) ∈ LG.LevelRing Φ K₀ (l ^ ν) ∧ Δ w ≠ 0 ∧
  ∀ (φ : Mx g ℤ) (U : Type) (τ τ' : U → Fin n → ℂ) (B : Subring (U → ℂ)) (ψ : B →+* ℂ) (t t' : Fn n → ℂ) (M : Mx g ℂ) s s' (γ γ' : Mx g ℤ_[l]),
    φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g → (∀ u, τ u ∈ Φ.T ∧ τ' u ∈ Φ.T ∧ Hom Φ (τ u) (τ' u) φ ∧ Δ (τ u) ≠ 0) →
    (∀ ν (G : Fn n), (fun τ : Φ.T => G τ) ∈ LG.LevelRing Φ K₀ (l ^ ν) → (∃ h : G ∘ τ ∈ B, ψ ⟨_, h⟩ = t G) ∧ ∃ h : G ∘ τ' ∈ B, ψ ⟨_, h⟩ = t' G) →
    (∀ i j, ∃ h : (fun u => IsogenyPeriodMatrix Φ (τ u) (τ' u) φ i j) ∈ B, ψ ⟨_, h⟩ = M i j) → (fun u => (Δ (τ u))⁻¹) ∈ B → s ∈ Φ.T → s' ∈ Φ.T →
    (∀ G : Fn n, (fun τ : Φ.T => G τ) ∈ RegK Φ K₀ → t G = G s ∧ t' G = G s') → Φ.Sends t (· s) γ → Φ.Sends t' (· s') γ' →
    ∃ φ₁ : Mx g ℤ, φ₁.map ((↑) : ℤ → ℤ_[l]) * γ = γ' * φ.map ((↑) : ℤ → ℤ_[l]) ∧ φ₁ᵀ * StandardAlternatingMatrix₂ ℤ g * φ₁ = μ • StandardAlternatingMatrix₂ ℤ g ∧ Hom Φ s s' φ₁ ∧ M = IsogenyPeriodMatrix Φ s s' φ₁
def AlgIso : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ s s' (φ : Mx g ℤ) (μ : ℕ), μ ≠ 0 → φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g → Alg Φ s → s' ∈ Φ.T → Hom Φ s s' φ → Alg Φ s'

end MumfordTateTateForms.LG.LevelRing.P
