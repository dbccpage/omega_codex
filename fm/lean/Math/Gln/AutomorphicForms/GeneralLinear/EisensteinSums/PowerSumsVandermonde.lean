import Mathlib

open Filter
open scoped Classical

noncomputable section
namespace GeneralLinearForms.EisensteinSums

def NthRootPowerSum : Prop := ∀ (f i : ℕ) (z : ℂ), 0 < f → 0 < i → ((Polynomial.nthRoots f z).map (· ^ i)).sum = if f ∣ i then (f : ℂ) * z ^ (i / f) else 0
def VandermondeMomentUniqueness : Prop := (∀ (ι : Type) (s : Finset ι) (x a : ι → ℂ), Set.InjOn x s → (∀ k : ℕ, ∑ i ∈ s, x i ^ k * a i = 0) → ∀ i ∈ s, a i = 0) ∧
  ∀ a b : Multiset ℂ, 0 ∉ a + b → (∀ j : ℕ, 0 < j → (a.map (· ^ j)).sum = (b.map (· ^ j)).sum) → a = b

def Act {X P I : Type} (φ : X → P → ℂ) (ξ : I → P → ℂ) (T : I → Equiv.Perm X) : Prop := LinearIndependent ℂ φ ∧ ∀ g x, φ (T g x) = ξ g * φ x
def Fr {X I : Type} (T : I → Equiv.Perm X) (g h : I) : Prop := ∀ x, ∀ n : ℕ, 0 < n → (T g ^ n) x ≠ (T h ^ n) x
def sm {X P : Type} (φ : X → P → ℂ) (m : Multiset X) : P → ℂ := (m.map φ).sum
def DifferenceProduct {P I : Type} [Fintype I] (ξ : I → P → ℂ) : P → ℂ := ∏ g, ∏ h ∈ Finset.univ.filter (· ≠ g), (ξ g - ξ h)
def MultisetCountsTendsto {X : Type} (𝒰 : Ultrafilter ℕ) (Z : ℕ → Multiset X) (U : Multiset X) : Prop := ∀ x, ∀ᶠ j in 𝒰, (Z j).count x = U.count x

def MultisetUltrafilterLimit : Prop := ∀ (X : Type) (𝒰 : Ultrafilter ℕ) (Z : ℕ → Multiset X) (r : ℕ), (∀ j, (Z j).card ≤ r) →
  (∃ U, MultisetCountsTendsto 𝒰 Z U ∧ U.card ≤ r) ∧ ∀ U, MultisetCountsTendsto 𝒰 Z U → (∀ᶠ j in 𝒰, U ≤ Z j) ∧ ∀ U', MultisetCountsTendsto 𝒰 Z U' → U' = U
def St_in : Prop := ∀ (X P I : Type) (φ : X → P → ℂ) (ξ : I → P → ℂ) (T : I → Equiv.Perm X) (g h : I), Act φ ξ T → Fr T g h →
  ∀ v ∈ Submodule.span ℂ (Set.range φ), (ξ g - ξ h) * v = 0 → v = 0
def PowerSumsInInvariantSubmodule : Prop := ∀ (P I : Type) [Fintype I] (ξ ψ : I → P → ℂ) (W : Submodule ℂ (P → ℂ)), (∀ g, ∀ w ∈ W, ξ g * w ∈ W) →
  (∀ j : ℕ, ∑ g, ξ g ^ j * ψ g ∈ W) → ∀ g, DifferenceProduct ξ * ψ g ∈ W
def St_co : Prop := ∀ (X P I : Type) [Fintype I] (φ : X → P → ℂ) (ξ : I → P → ℂ) (T : I → Equiv.Perm X), Act φ ξ T →
  ∃ D : (X →₀ ℂ) →ₗ[ℂ] (X →₀ ℂ), (∀ a, Finsupp.linearCombination ℂ φ (D a) = DifferenceProduct ξ * Finsupp.linearCombination ℂ φ a) ∧
    ∀ x, ∃ s : Finset X, ∀ a b : X →₀ ℂ, (∀ y ∈ s, a y = b y) → D a x = D b x
def St_lim : Prop := ∀ (X P I : Type) [Fintype I] (φ : X → P → ℂ) (ξ ψ : I → P → ℂ) (T : I → Equiv.Perm X) (o : I) (𝒰 : Ultrafilter ℕ) (Z : ℕ → Multiset X) (U : Multiset X),
  Act φ ξ T → ξ o = 1 → (∀ g, g ≠ o → Fr T g o) → (𝒰 : Filter ℕ) ≤ cofinite → (∀ j, sm φ (Z j) = ∑ g, ξ g ^ j * ψ g) → MultisetCountsTendsto 𝒰 Z U → DifferenceProduct ξ * sm φ U = DifferenceProduct ξ * ψ o
def St_bd : Prop := ∀ (X Y : Type) (D : X → Multiset Y), (∀ y, {x | y ∈ D x}.Finite) →
  (∀ (𝒰 : Ultrafilter ℕ) (Z : ℕ → Multiset X) (B : Multiset X), MultisetCountsTendsto 𝒰 Z B → MultisetCountsTendsto 𝒰 (fun j => (Z j).bind D) (B.bind D)) ∧
  ((∀ x, D x ≠ 0) → ∀ U : Multiset Y, {B : Multiset X | B.bind D = U}.Finite)

end GeneralLinearForms.EisensteinSums
