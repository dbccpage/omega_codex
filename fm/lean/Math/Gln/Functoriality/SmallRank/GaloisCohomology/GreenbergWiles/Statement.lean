import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Module

namespace PolarisedDeformation.GreenbergWilesCohomology
def Conj (c : G) : Prop := ∃ φ : Qb →+* ℂ, ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)
def Out (F : Fld) (T : Finset (Ideal Zb)) (P : Ideal Zb) : Prop := ∀ P' ∈ T, ¬ Same F P' P
def Reps (F : Fld) (T : Finset (Ideal Zb)) : Prop :=
  (∀ P ∈ T, P.IsMaximal) ∧ ∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P'

section
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]
def Z1 (F : Fld) (a : G → M ≃ₗ[k] M) : Set (Gal F → M) :=
  {c | (∀ g h : Gal F, c (g * h) = c g + a g (c h)) ∧
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal F, (g : G) ∈ Gal N → c g = 0}
def FramedCocycles (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal Zb)) (e : Ideal Zb → M) :
    Set ((Gal F → M) × (T → M)) :=
  {x | x.1 ∈ Z1 F a ∧ (∀ (P : T) (g : Gal F), (g : G) ∈ Dec P.1 → x.1 g = a g (x.2 P) - x.2 P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → Out F T P → Out F Q P → ∀ g : Gal F, (g : G) ∈ Ine P → x.1 g = 0) ∧
    ∀ P ∈ Q, ∀ g : Gal F, (g : G) ∈ Ine P → ∃ t : k, x.1 g = t • e P}
def DualSelmerCocycles₃ (F : Fld) (a : G → M ≃ₗ[k] M) (T Q : Finset (Ideal Zb)) (u : Ideal Zb → M →ₗ[k] k) :
    Set (Gal F → M) :=
  {c | c ∈ Z1 F a ∧
    (∀ P : Ideal Zb, P.IsMaximal → Out F T P → ∀ g : Gal F, (g : G) ∈ Ine P → c g = 0) ∧
    ∀ P ∈ Q, ∀ g : Gal F, IsFrob F P g → u P (c g) = 0}
def H0 (F : Fld) (a : G → M ≃ₗ[k] M) : Set M := {m | ∀ g ∈ Gal F, a g m = m}
noncomputable def rk (a : G → M ≃ₗ[k] M) (c : G) : ℕ :=
  finrank k (LinearMap.range ((LinearMap.id : M →ₗ[k] M) + (a c : M →ₗ[k] M)))
end

structure Setup (l : ℕ) (F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
    (B : M →ₗ[k] M' →ₗ[k] k) (T : Finset (Ideal Zb)) : Prop where
  prime : l.Prime
  tr : TR F
  fin : Finite k
  char : (l : k) = 0
  fd : Module.Finite k M
  fd' : Module.Finite k M'
  hom : IsHom (Gal F) a
  hom' : IsHom (Gal F) a'
  sm : LocalLiftingRing.Sm (Gal F) a
  left : ∀ m, (∀ m', B m m' = 0) → m = 0
  right : ∀ m', (∀ m, B m m' = 0) → m' = 0
  tw : ∀ g ∈ Gal F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l = 1 → g ζ = ζ ^ n) →
    ∀ m m', B (a g m) (a' g m') = (n : k) * B m m'
  reps : Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → Out F T P → (l : Zb) ∉ P
  unr : ∀ P : Ideal Zb, P.IsMaximal → Out F T P → ∀ g ∈ Ine P ⊓ Gal F, a g = 1

def GreenbergWilesInequality : Prop := ∀ (l : ℕ) (F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
  (B : M →ₗ[k] M' →ₗ[k] k) (T Q : Finset (Ideal Zb)) (e : Ideal Zb → M) (ρ t : ℕ),
  Setup l F k M M' a a' B T → Reps F Q → (∀ P ∈ Q, Out F T P) →
  (∀ P ∈ Q, loc F P ≤ Gal (cyc (l ^ 2))) → (∀ P ∈ Q, ∀ g ∈ loc F P, a g (e P) = e P) →
  (∀ P ∈ Q, ∀ g ∈ loc F P, ∃ n : ℕ, ¬ l ∣ n ∧ a g ^ n = 1) →
  (∀ c ∈ Gal F, Conj c → ρ ≤ rk a c) →
  (t = 0 ∨ t = 1 ∧ ∃ τ : M →ₗ[k] k, (∀ g ∈ Gal F, ∀ m, τ (a g m) = τ m) ∧
    ∃ c ∈ Gal F, Conj c ∧ ∃ m, m + a c m = 0 ∧ τ m ≠ 0) →
  Module.Finite k (Submodule.span k (FramedCocycles F a T Q e)) ∧
  Module.Finite k (Submodule.span k (DualSelmerCocycles₃ F a' T Q fun P => B (e P))) ∧
  finrank k (Submodule.span k (FramedCocycles F a T Q e)) + finrank ℚ F * ρ + t ≤
    finrank k (Submodule.span k (DualSelmerCocycles₃ F a' T Q fun P => B (e P))) + Q.card

def LiftingObstructions : Prop := ∀ (l : ℕ) (F : Fld) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
  (B : M →ₗ[k] M' →ₗ[k] k) (T : Finset (Ideal Zb)) (ρ r : ℕ) (Γ₁ Γ₂ : Type) [Group Γ₁] [Group Γ₂]
  [Finite Γ₂] (π : Γ₂ →* Γ₁) (ι : (Fin r → M) → Γ₂) (σ : G → Γ₁) (τ : Ideal Zb → G → Γ₂),
  Setup l F k M M' a a' B T → l ≠ 2 → (∀ c ∈ Gal F, Conj c → rk a c ≤ ρ) →
  Function.Surjective π → Function.Injective ι → (∀ v w, ι (v + w) = ι v * ι w) →
  (∀ γ, π γ = 1 ↔ γ ∈ Set.range ι) →
  (∀ g ∈ Gal F, ∀ γ, π γ = σ g → ∀ v, γ * ι v * γ⁻¹ = ι fun i => a g (v i)) →
  IsHom (Gal F) σ → LocalLiftingRing.Sm (Gal F) σ →
  (∀ P : Ideal Zb, P.IsMaximal → Out F T P → ∀ g ∈ Ine P ⊓ Gal F, σ g = 1) →
  (∀ P ∈ T, IsHom (loc F P) (τ P) ∧ LocalLiftingRing.Sm (loc F P) (τ P) ∧ ∀ g ∈ loc F P, π (τ P g) = σ g) →
  finrank k (Submodule.span k (FramedCocycles F a T ∅ fun _ => 0)) + finrank k (Submodule.span k (H0 F a')) +
    finrank ℚ F * ρ < r + finrank k M →
  ∃ u : Fin r → k, u ≠ 0 ∧ ∃ (s : G → Γ₂) (β : Ideal Zb → Fin r → M),
    (∀ g ∈ Gal F, π (s g) = σ g) ∧ LocalLiftingRing.Sm (Gal F) s ∧
    (∀ g ∈ Gal F, ∀ h ∈ Gal F, ∃ v, ∑ i, u i • v i = 0 ∧ s (g * h) = ι v * s g * s h) ∧
    (∀ P : Ideal Zb, P.IsMaximal → Out F T P → ∀ g ∈ Ine P ⊓ Gal F,
      ∃ v, ∑ i, u i • v i = 0 ∧ s g = ι v) ∧
    ∀ P ∈ T, ∀ g ∈ loc F P, ∃ v, ∑ i, u i • v i = 0 ∧
      s g = ι v * (ι (β P) * τ P g * (ι (β P))⁻¹)

end PolarisedDeformation.GreenbergWilesCohomology
