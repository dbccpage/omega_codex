import Mathlib

namespace ImprimitiveImage

open TensorProduct Matrix

universe u

def QuotientSameDimensionInjective : Prop :=
  ∀ (C B : Type u) [CommRing C] [CommRing B] [IsDomain C] [IsNoetherianRing C] [IsLocalRing C]
    (f : C →+* B), Function.Surjective f → ringKrullDim B = ringKrullDim C → Function.Injective f

def CompletionAsPowerSeriesQuotient : Prop :=
  ∀ (O O'' R B C : Type u) [CommRing O] [CommRing O''] [CommRing R] [CommRing B] [CommRing C]
    [Algebra O O''] [Algebra O R] [Algebra O B] [Module.Finite O O''] [Module.Free O O'']
    [Nontrivial O''] [IsNoetherianRing B] [IsNoetherianRing C] (m D : ℕ)
    (f : MvPowerSeries (Fin m) C →+* B ⊗[O] O''),
    (Subsingleton C ∨ (IsDomain C ∧ ringKrullDim C = ((1 + D : ℕ) : WithBot ℕ∞))) →
    Function.Surjective f →
    ringKrullDim R = ((1 + m ^ 2 + D : ℕ) : WithBot ℕ∞) →
    Nonempty (MvPowerSeries (Fin m) R ≃ₐ[O] MvPowerSeries (Fin (m ^ 2)) B) →
    ringKrullDim B = ((1 + D + m : ℕ) : WithBot ℕ∞) ∧ Function.Bijective f ∧
      IsDomain (R ⊗[O] O'')

def BlockTriangularReductionLattice : Prop :=
  ∀ (G O' O E : Type u) [Group G] [CommRing O'] [CommRing O] [IsDomain O] [Field E]
    [Algebra O' O] [Algebra O E] [IsFractionRing O E] (m k : ℕ) (ϖ : O') (π : O)
    (b : Fin m → ℕ) (ρ : G →* GL (Fin m) O'),
    π ≠ 0 → π ^ k = algebraMap O' O ϖ → (∀ i, 1 ≤ b i ∧ b i ≤ k) →
    (∀ s i j, b j < b i → ϖ ∣ (ρ s).val i j) →
    (¬ IsUnit (algebraMap O' O ϖ) → ¬ IsUnit π) ∧
    ∃ (ρ' : G →* GL (Fin m) O) (g : GL (Fin m) E),
      g.val = diagonal (fun i => algebraMap O E (π ^ (k - b i))) ∧
      (∀ s, GeneralLinearGroup.map (algebraMap O E) (ρ' s) =
        g * GeneralLinearGroup.map ((algebraMap O E).comp (algebraMap O' O)) (ρ s) * g⁻¹) ∧
      (∀ s i j, b i = b j → (ρ' s).val i j = algebraMap O' O ((ρ s).val i j)) ∧
      (∀ s i j, b i ≠ b j → π ∣ (ρ' s).val i j)

def tailProductDiagonal {A : Type u} [CommRing A] (m : ℕ) (y : ℕ → A) (i : Fin m) : A :=
  ∏ a ∈ Finset.Ico i.val (m - 1), y a

def DiagonalConjugationFamily : Prop :=
  ∀ (G O E A : Type u) [Group G] [CommRing O] [IsDomain O] [Field E] [Algebra O E]
    [IsFractionRing O E] [CommRing A] [IsDomain A] [Algebra O A] (m : ℕ) (l : O) (d : ℕ → E)
    (c : ℕ → O) (y z : ℕ → A) (ρ ρ' : G →* GL (Fin m) O),
    Function.Injective (algebraMap O A) → (∀ i, i < m → d i ≠ 0) →
    (∀ i, i + 1 < m → d i = algebraMap O E (c i) * d (i + 1)) →
    (∀ i, i + 1 < m → y i * z i = algebraMap O A (c i)) →
    (∀ s, ((ρ' s).val.map (algebraMap O E)) * diagonal (fun i : Fin m => d i) =
      diagonal (fun i : Fin m => d i) * (ρ s).val.map (algebraMap O E)) →
    (∀ s i j, l * ∏ a ∈ Finset.range (m - 1), c a ∣ ((ρ s).val - 1) i j) →
    ∃ ρt : G →* GL (Fin m) A,
      (∀ s, (ρt s).val * diagonal (tailProductDiagonal m y) =
        diagonal (tailProductDiagonal m y) * (ρ s).val.map (algebraMap O A)) ∧
      (∀ s i j, algebraMap O A l ∣ ((ρt s).val - 1) i j) ∧
      (∀ φ : A →ₐ[O] O, (∀ i, i + 1 < m → φ (y i) = 1) →
        ∀ s, (ρt s).val.map φ = (ρ s).val) ∧
      (∀ φ : A →ₐ[O] O, (∀ i, i + 1 < m → φ (z i) = 1) →
        ∀ s, (ρt s).val.map φ = (ρ' s).val) ∧
      (∀ (L : Type u) [Field L] [Algebra O L] (φ : A →ₐ[O] L),
        Function.Injective (algebraMap O L) → ∃ h : GL (Fin m) L, ∀ s,
          GeneralLinearGroup.map (φ : A →+* L) (ρt s) =
            h * GeneralLinearGroup.map (algebraMap O L) (ρ s) * h⁻¹)

def UpperTriangularContractionFamily : Prop :=
  ∀ (G O' A : Type u) [Group G] [CommRing O'] [CommRing A] [Algebra O' A] (m : ℕ) (𝔪 : Ideal O')
    (ρ' : G →* GL (Fin m) O') (g : GL (Fin m) A) (y : A),
    (∀ s i j, j < i → (ρ' s).val i j = 0) → (∀ s i j, ((ρ' s).val - 1) i j ∈ 𝔪) →
    ∃ ρt : G →* GL (Fin m) A,
      (∀ s, (g⁻¹ * ρt s * g).val * diagonal (fun i : Fin m => y ^ (m - 1 - i.val)) =
        diagonal (fun i : Fin m => y ^ (m - 1 - i.val)) * (ρ' s).val.map (algebraMap O' A)) ∧
      (∀ s i j, j < i → (g⁻¹ * ρt s * g).val i j = 0) ∧
      (∀ s i, (g⁻¹ * ρt s * g).val i i = algebraMap O' A ((ρ' s).val i i)) ∧
      (∀ s i j, ((ρt s).val - 1) i j ∈ 𝔪.map (algebraMap O' A)) ∧
      (∀ (φ : A →ₐ[O'] O') (g₀ : GL (Fin m) O'), φ y = 1 → g.val.map φ = g₀.val →
        ∀ s, (ρt s).val.map φ = (g₀ * ρ' s * g₀⁻¹).val) ∧
      (∀ φ : A →ₐ[O'] O', φ y = 0 → g.val.map φ = 1 →
        ∀ s, (ρt s).val.map φ = diagonal (fun i => (ρ' s).val i i))

end ImprimitiveImage
