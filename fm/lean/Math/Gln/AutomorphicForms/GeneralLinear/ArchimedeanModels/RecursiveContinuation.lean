import Mathlib

open Complex

namespace GeneralLinearForms.ArchimedeanModels

def St_ext : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (δ σ₀ : ℝ) (J : ℕ) (k : ℤ) (D : ℕ → V →ₗ[ℂ] V) (h₀ : ℤ → V →ₗ[ℂ] (ℂ → ℂ)) (u : ℤ → ℂ → ℂ), 0 < δ →
  (∀ i, Differentiable ℂ (u i)) → (∀ i v, DifferentiableOn ℂ (h₀ i v) {s | σ₀ < s.re}) →
  (∀ i v s, σ₀ < s.re → h₀ i v s = ∑ j ∈ Finset.range (J + 1), u i s ^ j * h₀ (i + k) (D j v) (s + δ)) →
  ∃ H : ℤ → V →ₗ[ℂ] (ℂ → ℂ), (∀ i v, Differentiable ℂ (H i v)) ∧ (∀ i v s, σ₀ < s.re → H i v s = h₀ i v s) ∧
    ∀ i v s, H i v s = ∑ j ∈ Finset.range (J + 1), u i s ^ j * H (i + k) (D j v) (s + δ)
def Top {V : Type} [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] (ℂ → ℂ)) (s₀ : ℂ) (ν : ℕ) (ℓ : V →ₗ[ℂ] ℂ) : Prop :=
  (∀ v, ∀ m < ν, iteratedDeriv m (H v) s₀ = 0) ∧ (∀ v, ℓ v = iteratedDeriv ν (H v) s₀) ∧ ℓ ≠ 0
def EntireFamilyLeadingCoefficientExists : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] (ℂ → ℂ)) (s₀ : ℂ), (∀ v, Differentiable ℂ (H v)) → (∃ v s, H v s ≠ 0) → ∃ ν ℓ, Top H s₀ ν ℓ
def LeadingCoefficientLinearRelations : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] (ℂ → ℂ)) (s₀ : ℂ) (ν : ℕ) (ℓ : V →ₗ[ℂ] ℂ), (∀ v, Differentiable ℂ (H v)) → Top H s₀ ν ℓ →
  ∀ (A : Type) (S : Finset A) (φ : A → ℂ → ℂ) (w : A → V) (v : V), (∀ a ∈ S, Differentiable ℂ (φ a)) → (∀ s, H v s = ∑ a ∈ S, φ a s * H (w a) s) → ℓ v = ∑ a ∈ S, φ a s₀ * ℓ (w a)
def Van (F : ℂ → ℂ) (s₀ : ℂ) (m : ℕ) : Prop := ∀ a < m, iteratedDeriv a F s₀ = 0
def TPo {V : Type} [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] (ℂ → ℂ)) (G : ℂ → ℂ) (s₀ : ℂ) : Prop := ∃ (v : V) (m : ℕ), Van G s₀ (m + 1) ∧ iteratedDeriv m (H v) s₀ ≠ 0
def St_van : Prop := ∀ (F F' : ℂ → ℂ) (s₀ : ℂ) (m m' : ℕ), Differentiable ℂ F → Differentiable ℂ F' → Van F s₀ m → Van F' s₀ m' → Van (fun s => F s * F' s) s₀ (m + m') ∧
  (iteratedDeriv m F s₀ ≠ 0 → iteratedDeriv m' F' s₀ ≠ 0 → iteratedDeriv (m + m') (fun s => F s * F' s) s₀ ≠ 0)
def St_last : Prop := ∀ (T : ℤ → ℂ → Prop) (δ σ₀ : ℝ) (k k' : ℤ) (i : ℤ) (s : ℂ), 0 < δ → (∀ i s, σ₀ < s.re → ¬ T i s) → T i s →
  ∃ i₀ s₀, T i₀ s₀ ∧ ¬ T (i₀ + k) (s₀ + δ) ∧ ¬ T (i₀ + k') (s₀ + δ)
def St_kill : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (H H' : V →ₗ[ℂ] (ℂ → ℂ)) (G G' p : ℂ → ℂ) (E : V →ₗ[ℂ] V) (s₀ : ℂ) (δ : ℂ) (ν : ℕ) (ℓ : V →ₗ[ℂ] ℂ),
  (∀ v, Differentiable ℂ (H v)) → (∀ v, Differentiable ℂ (H' v)) → Differentiable ℂ G → Differentiable ℂ G' → Differentiable ℂ p →
  (∀ s, G s = p s * G' (s + δ)) → (∀ v s, H (E v) s = p s * H' v (s + δ)) → Top H s₀ ν ℓ → TPo H G s₀ → ¬ TPo H' G' (s₀ + δ) → ∀ v, ℓ (E v) = 0

end GeneralLinearForms.ArchimedeanModels
