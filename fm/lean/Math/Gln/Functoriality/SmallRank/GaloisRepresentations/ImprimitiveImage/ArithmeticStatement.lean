import Mathlib

namespace ImprimitiveImage

open NumberField

universe u

def IsFrobeniusAboveRationalPrime (Ω : Type u) [Field Ω] [NumberField Ω] (σ : Ω ≃ₐ[ℚ] Ω) (p : ℕ) : Prop :=
  ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧ (p : 𝓞 Ω) ∈ P ∧ ∀ x : 𝓞 Ω, σ • x - x ^ p ∈ P

def ExistsSplitPrimeNotOneMod : Prop :=
  ∀ (Ω : Type u) [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] (K : IntermediateField ℚ Ω)
    [IsGalois ℚ K] (d : ℕ) (δ ζ : Ω), d.Prime → 3 < d → ¬ (d : ℤ) ∣ discr K →
    δ ^ 2 = -(d : Ω) → IsPrimitiveRoot ζ d →
    ∃ σ : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ K, σ x = x) ∧ σ δ = δ ∧
      ∀ p : ℕ, p.Prime → p ≠ d → IsFrobeniusAboveRationalPrime Ω σ p → ¬ p ≡ 1 [MOD d]

def ExistsPrimeConjugationFrobenius : Prop :=
  ∀ (Ω : Type u) [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] (K : IntermediateField ℚ Ω)
    [IsGalois ℚ K] [IsTotallyReal K] (d n : ℕ) (δ ζ : Ω), d.Prime → ¬ (d : ℤ) ∣ discr K →
    δ ^ 2 = -(d : Ω) → 0 < n → ¬ d ∣ n → IsPrimitiveRoot ζ n →
    ∃ σ : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ K, σ x = x) ∧ σ δ = δ ∧ σ ζ = ζ⁻¹ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ n → IsFrobeniusAboveRationalPrime Ω σ p → n ∣ p + 1

def RootOfUnityForcesEllTwo : Prop :=
  ∀ (L : Type u) [Field L] (p₀ p₁ l : ℕ) [Fact p₀.Prime] [Fact p₁.Prime] (ζ : L),
    2 < p₀ → 2 < p₁ → p₀ - 1 ∣ p₁ + 1 → Nonempty (L →+* ℚ_[p₀]) → Nonempty (L →+* ℚ_[p₁]) →
    l.Prime → IsPrimitiveRoot ζ l → l = 2

def SplitPrimesNonPowerResidue : Prop :=
  ∀ (Ω : Type u) [Field Ω] [NumberField Ω] [IsGalois ℚ Ω] (m s p d : ℕ) (δ ζ α : Ω),
    m.Prime → m ≠ 2 → 1 ≤ s → p.Prime → δ ^ 2 = -(d : Ω) → IsPrimitiveRoot ζ (m ^ s) →
    α ^ m = (p : Ω) →
    ∃ σ : Ω ≃ₐ[ℚ] Ω, σ δ = δ ∧ σ ζ = ζ ∧
      ∀ t : ℕ, t.Prime → t ≠ m → t ≠ p → IsFrobeniusAboveRationalPrime Ω σ t →
        t ≡ 1 [MOD m ^ s] ∧ ¬ ∃ x : ZMod t, x ^ m = (p : ZMod t)

def ResidueCardOrderValuation : Prop :=
  ∀ (G Γ : Type u) [Group G] [Group Γ] [Finite Γ] (m t p f : ℕ) (ν : G →* Γ)
    (ε : G →* (ZMod t)ˣ) (g₀ : G), m.Prime → t.Prime → 1 ≤ f →
    t ≡ 1 [MOD m ^ (padicValNat m (Nat.card Γ) + 1 + padicValNat m f)] →
    (¬ ∃ x : ZMod t, x ^ m = (p : ZMod t)) →
    ((ε g₀ : ZMod t) = (p : ZMod t) ^ f ∨ (ε g₀⁻¹ : ZMod t) = (p : ZMod t) ^ f) →
    ∃ c o' : ℕ, orderOf ((p : ZMod t) ^ f) = m ^ c * o' ∧ ¬ m ∣ o' ∧
      padicValNat m (Nat.card Γ) + 1 ≤ c ∧
      ν (g₀ ^ (Nat.card Γ * o' * m ^ (c - 1 - padicValNat m (Nat.card Γ)))) = 1 ∧
      orderOf (ε (g₀ ^ (Nat.card Γ * o' * m ^ (c - 1 - padicValNat m (Nat.card Γ))))) = m

def ReductionInducedFromUnramified : Prop :=
  ∀ (k V : Type u) [Field k] [AddCommGroup V] [Module k V] (m : ℕ) (β z : k)
    (A : Module.End k V), 1 ≤ m → Module.finrank k V = m → β ≠ 0 → orderOf z = m →
    (∀ j : ℕ, A.HasEigenvalue (β * z ^ j)) →
    ∃ (w : V) (v : Module.Basis (Fin m) k V), (∀ i, v i = (A ^ i.val) w) ∧
      A ^ m = algebraMap k _ (β ^ m)

def FrobeniusPermutesEigenlines : Prop :=
  ∀ (F V Γ : Type u) [Field F] [AddCommGroup V] [Module F V] [Group Γ]
    (r : Representation F Γ V) (m t q : ℕ) (ζ : F) (x φ : Γ),
    Module.finrank F V = m → t.Prime → m < t → orderOf (q : ZMod t) = m → 1 ≤ m →
    IsPrimitiveRoot ζ t → x ^ t = 1 → (∀ j : ℕ, Module.End.HasEigenvalue (r x) (ζ ^ q ^ j)) →
    φ * x * φ⁻¹ = x ^ q →
    (∀ W : Submodule F V, (∀ g, ∀ w ∈ W, r g w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ (v : Module.Basis (Fin m) F V) (σ : Γ →* Equiv.Perm (Fin m)),
      (∀ g i, r g (v i) ∈ Submodule.span F {v (σ g i)}) →
      σ x = 1 ∧ ∀ i j, (σ φ).SameCycle i j

def TameInertiaFixesLines : Prop :=
  ∀ (I : Type u) [Group I] (m t : ℕ) (σ : I →* Equiv.Perm (Fin m)),
    t.Prime → m < t → (Nat.card I = 1 ∨ Nat.card I = t) → σ = 1

def WildInertiaDigitBound : Prop :=
  ∀ (F V I : Type u) [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V] [Group I]
    (r : Representation F I V) (m l e h : ℕ) [CharP F l] (P : Subgroup I) (s : I) (ω : F)
    (v : Module.Basis (Fin m) F V) (σ : I →* Equiv.Perm (Fin m)),
    l.Prime → ((e = 1 ∧ m ^ 2 + 1 < l) ∨ (e.Prime ∧ m < e ∧ e * m ^ 2 < l)) → 1 ≤ h →
    (∀ g ∈ P, ∃ k : ℕ, r g ^ l ^ k = 1) → (∀ g, ∃ a ∈ P, ∃ n : ℕ, r g = r a * r s ^ n) →
    IsPrimitiveRoot ω (l ^ h - 1) →
    (∀ μ, Module.End.HasEigenvalue (r (s ^ e)) μ → ∃ n : ℕ → ℕ, (∀ j, n j ≤ e * (m - 1)) ∧
      μ = ω ^ ∑ j ∈ Finset.range h, n j * l ^ j) →
    (∀ g i, r g (v i) ∈ Submodule.span F {v (σ g i)}) → σ = 1

def Height : Prop :=
  ∀ (R M₁ M M₂ N₁ N N₂ : Type u) [CommRing R] [AddCommGroup M₁] [AddCommGroup M] [AddCommGroup M₂]
    [AddCommGroup N₁] [AddCommGroup N] [AddCommGroup N₂] [Module R M₁] [Module R M] [Module R M₂]
    [Module R N₁] [Module R N] [Module R N₂] (i : M₁ →ₗ[R] M) (p : M →ₗ[R] M₂) (i' : N₁ →ₗ[R] N)
    (p' : N →ₗ[R] N₂) (f₁ : N₁ →ₗ[R] M₁) (f : N →ₗ[R] M) (f₂ : N₂ →ₗ[R] M₂) (c : R),
    Function.Injective i → p ∘ₗ i = 0 → Function.Surjective p → Function.Exact i' p' →
    i ∘ₗ f₁ = f ∘ₗ i' → p ∘ₗ f = f₂ ∘ₗ p' → Function.Injective f₂ →
    (∀ y : M, c • y ∈ LinearMap.range f) →
    (∀ y : M₁, c • y ∈ LinearMap.range f₁) ∧ ∀ y : M₂, c • y ∈ LinearMap.range f₂

def Digits : Prop :=
  ∀ (F : Type u) [Field F] (l d h n₀ : ℕ) (n : ℕ → ℕ), 2 ≤ l → 1 ≤ d → 1 ≤ h → d ∣ h →
    (∀ j, n j ≤ n₀) →
    (∀ (u : F) (y : ℕ → F), (∀ j, j < d → y j ^ l = u ^ n j * y (j + 1)) → y d = y 0 → y 0 ≠ 0 →
      y 0 ^ (l ^ d - 1) = u ^ ∑ j ∈ Finset.range d, n j * l ^ (d - 1 - j)) ∧
    ∀ (ω : F) (a : ℕ), ω ^ (l ^ h - 1) = 1 → ∃ n' : ℕ → ℕ, (∀ j, n' j ≤ n₀) ∧
      (ω ^ ((l ^ h - 1) / (l ^ d - 1))) ^ ((∑ j ∈ Finset.range d, n j * l ^ (d - 1 - j)) * l ^ a) =
        ω ^ ∑ j ∈ Finset.range h, n' j * l ^ j

end ImprimitiveImage
