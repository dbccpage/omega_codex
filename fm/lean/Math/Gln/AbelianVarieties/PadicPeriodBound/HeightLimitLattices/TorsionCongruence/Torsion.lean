import Mathlib

open scoped NumberField
open Complex

namespace MumfordTateTateForms

noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * x)

noncomputable def pt {n : ℕ} (N : ℕ) (P : Fin n → ZMod N) : Fin n → ℝ := fun i => ((P i).val : ℝ) / N

def Four {n : ℕ} (B c : ℝ) (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∃ a : (Fin n → ℤ) → ℂ, (∀ m, ‖a m‖ ≤ B * Real.exp (-c * ∑ i, |(m i : ℝ)|)) ∧
    ∀ x, HasSum (fun m => a m * ee (∑ i, (m i : ℝ) * x i)) (f x)

structure GalRep (K : IntermediateField ℚ ℂ) (n : ℕ) where
  r : (N : ℕ) → (ℂ ≃ₐ[K] ℂ) →* Matrix (Fin n) (Fin n) (ZMod N)
  rep_castHom_compatible : ∀ {M N : ℕ} (h : M ∣ N), N ≠ 0 → ∀ γ, (r N γ).map (ZMod.castHom h (ZMod M)) = r M γ
  χ : (N : ℕ) → (ℂ ≃ₐ[K] ℂ) →* ZMod N
  χ_spec : ∀ N : ℕ, N ≠ 0 → ∀ γ : ℂ ≃ₐ[K] ℂ, γ (ee (1 / N)) = ee (1 / N) ^ (χ N γ).val
  ψ : Matrix (Fin n) (Fin n) ℤ
  ψ_ne : ψ ≠ 0
  ψ_eq : ∀ N : ℕ, N ≠ 0 → ∀ γ, r N γ * ψ.map (Int.cast : ℤ → ZMod N) * (r N γ).transpose
    = χ N γ • ψ.map (Int.cast : ℤ → ZMod N)

variable {K : IntermediateField ℚ ℂ} {n : ℕ}

structure Level (X : GalRep K n) (C c ν : ℝ) (N : ℕ) where
  L : IntermediateField K ℂ
  [nf : NumberField L]
  [gal : IsGalois K L]
  ext : ∀ τ : L ≃ₐ[K] L, ∃ γ : ℂ ≃ₐ[K] ℂ, ∀ x : L, γ x = τ x
  through : ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ x : L, γ x = x) → X.r N γ = 1
  zeta : ee (1 / N) ∈ L
  deg : (Module.finrank ℚ L : ℝ) ≤ Real.exp (C * Real.log N)
  small : ∃ ω : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → 𝓞 L,
    LinearIndependent ℚ (fun b => (ω b : L)) ∧
      ∀ b (σ : L →+* ℂ), ‖σ (ω b)‖ ≤ Real.exp (C * Real.log N)
  Q₁ : Fin n → (Fin n → ZMod N) → 𝓞 L
  Q₂ : Fin n → (Fin n → ZMod N) → 𝓞 L
  Q₁_ne : ∀ a P, Q₁ a P ≠ 0
  Q₂_ne : ∀ a P, Q₂ a P ≠ 0
  house₁ : ∀ a P (σ : L →+* ℂ), ‖σ (Q₁ a P)‖ ≤ Real.exp (C * Real.log N ^ 4)
  house₂ : ∀ a P (σ : L →+* ℂ), ‖σ (Q₂ a P)‖ ≤ Real.exp (C * Real.log N ^ 4)
  equiv : ∀ a P (γ : ℂ ≃ₐ[K] ℂ), γ (((Q₁ a P : L) : ℂ) / ((Q₂ a P : L) : ℂ))
    = ((Q₁ a ((X.r N γ).mulVec P) : L) : ℂ) / ((Q₂ a ((X.r N γ).mulVec P) : L) : ℂ)
  α : Fin n → (Fin n → ℝ) → ℂ
  β : Fin n → (Fin n → ℝ) → ℂ
  Good : Fin n → Finset (Fin n → ZMod N)
  share : ∀ a, (1 - ν) * (N : ℝ) ^ n ≤ (Good a).card
  val : ∀ a, ∀ P ∈ Good a,
    β a (pt N P) * (((Q₁ a P : L) : ℂ) / ((Q₂ a P : L) : ℂ)) = α a (pt N P)
  low : ∀ a, ∀ P ∈ Good a, Real.exp (-C * Real.log N ^ 3) ≤ ‖β a (pt N P)‖
  near : ∀ a, ∀ P ∈ Good a, ‖α a (pt N P) - ee (pt N P a) * β a (pt N P)‖
    ≤ Real.exp (-Real.log N ^ 2) * ‖β a (pt N P)‖
  fourα : ∀ a, Four (Real.exp (C * Real.log N ^ 3)) c (α a)
  fourβ : ∀ a, Four (Real.exp (C * Real.log N ^ 3)) c (β a)

def TorsionData (X : GalRep K n) (l l' : ℕ) : Prop :=
  ∃ (C c : ℝ) (ν : ℕ → ℝ), 0 < c ∧ Filter.Tendsto ν Filter.atTop (nhds 0) ∧
    ∀ a b : ℕ, C ≤ ((l ^ a * l' ^ b : ℕ) : ℝ) →
      Nonempty (Level X C c (ν (l ^ a * l' ^ b)) (l ^ a * l' ^ b))

def FormFixed {S : Type*} [CommRing S] {k : ℕ} (R : Matrix (Fin n) (Fin n) S) (u : S)
    (e : (Fin (2 * k) → Fin n) → S) : Prop :=
  ∀ j : Fin (2 * k) → Fin n, ∑ i : Fin (2 * k) → Fin n, e i * ∏ s, R (i s) (j s) = u ^ k * e j

def FixedMod (X : GalRep K n) {k : ℕ} (N : ℕ) (e : (Fin (2 * k) → Fin n) → ℤ) : Prop :=
  ∀ γ, FormFixed (X.r N γ) (X.χ N γ) (fun i => (e i : ZMod N))

def ShortFixed (X : GalRep K n) (l l' : ℕ) : Prop :=
  ∀ (k b : ℕ) (δ : ℝ), 0 < δ → ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ e : (Fin (2 * k) → Fin n) → ℤ,
    FixedMod X (l ^ a * l' ^ b) e →
    (∀ i, |(e i : ℝ)| ≤ ((l ^ a * l' ^ b : ℕ) : ℝ) ^ (1 - δ)) →
    FixedMod X (l ^ a * l' ^ b * l') e

def CoreStatement : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], I ∈ K → ∀ (n : ℕ) (X : GalRep K n) (l l' : ℕ),
    l.Prime → l'.Prime → TorsionData X l l' → ShortFixed X l l'

end MumfordTateTateForms
