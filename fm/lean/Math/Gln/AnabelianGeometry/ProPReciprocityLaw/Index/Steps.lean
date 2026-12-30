import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Filter Matrix Family ProP.Count

variable {g n m r p : ℕ} [Fact p.Prime]

def moduli (Ω : Mat g ℂ) : Set ℂ := {c | ∃ β β', c = null Ω β / null Ω β'}

def FixesAlgebraic (f : ℂ → ℂ) : Prop := ∀ c, IsAlgebraic ℚ c → f c = c

def IsSmall (t : Fin (m + 1) → ℂ) (D : ℕ) (c : ℂ) : Prop :=
  ∃ P : MvPolynomial (Option (Fin (m + 1))) ℤ, P ≠ 0 ∧ Bound.SizeLE D P ∧
    MvPolynomial.aeval (fun o : Option (Fin (m + 1)) => o.elim c t) P = 0

def geometricGalois (t : Fin (m + 1) → ℂ) (G : Set ℂ) : Subgroup (ℂ ≃+* ℂ) :=
  fixingSubgroup _ (insert (t 0) G ∪ algebraicOver (Set.range (Fin.tail t)))

def IsMonodromyGroup (N : Subgroup (ℂ ≃+* ℂ)) (Ω : Fin n → Mat g ℂ)
    (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 →
    (∀ γ ∈ Γ, ∃ σ ∈ N, ∀ i, IsTateMatrix σ (Ω i) (Ω i) ((γ i).val.map (Int.cast : ℤ → ℤ_[l]))) ∧
    ∀ σ ∈ N, ∀ a : ℕ, ∃ γ ∈ Γ, ∀ i,
      (tate l (Ω i) σ).map (PadicInt.toZModPow a) = (γ i).val.map Int.cast

def VariationExists : Prop :=
  ∀ m k : ℕ, ∃ C : ℕ, ∀ (D : ℕ) (t : Fin (m + 1) → ℂ) (G : Finset ℂ), 2 ≤ D →
    AlgebraicIndependent ℚ t → G.card ≤ k → (∀ c ∈ G, IsSmall t D c) →
    ∃ σ : ℂ ≃+* ℂ, FixesAlgebraic σ ∧ ∀ (g n : ℕ) (Ω : Fin n → Mat g ℂ),
      (∀ i, IsPeriodMatrix (Ω i) ∧ moduli (Ω i) ⊆ σ '' G) →
      ∃ (Γ : Subgroup (Fin n → GL (Fin (g + g)) ℤ)) (X : Type) (_ : TopologicalSpace X)
        (_ : MulAction Γ X) (V : Variation (D ^ (C + 1)) Γ X) (x : X), V.period x = Ω ∧
        IsMonodromyGroup (geometricGalois (σ ∘ t) (σ '' G)) Ω Γ ∧
        ∀ i, (∀ y, V.period y i = Ω i) → IsVarietyOver (Set.range (Fin.tail (σ ∘ t))) (Ω i)

def hull (G : Set ℂ) : Subring ℂ := (integralClosure (Algebra.adjoin ℚ G) ℂ).toSubring

structure IsSpecialisation (G : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  fixesAlgebraic : FixesAlgebraic ψ
  map_add : ∀ a ∈ hull G, ∀ b ∈ hull G, ψ (a + b) = ψ a + ψ b
  map_mul : ∀ a ∈ hull G, ∀ b ∈ hull G, ψ (a * b) = ψ a * ψ b

def Lifts (G : Set ℂ) (ψ : ℂ → ℂ) (σ σ' : ℂ ≃+* ℂ) : Prop :=
  (∀ c ∈ G, σ c = c) ∧ ∀ c ∈ hull G, ψ (σ c) = σ' (ψ c)

def decompositionSet (G : Set ℂ) (ψ : ℂ → ℂ) : Set (ℂ ≃+* ℂ) := {σ | ∃ σ', Lifts G ψ σ σ'}

def LiftsExist : Prop :=
  ∀ G₀ : Finset ℂ, ∃ G : Finset ℂ, G₀ ⊆ G ∧ ↑G ⊆ algebraicOver G₀ ∧ ∀ ψ, IsSpecialisation G ψ →
    ∀ σ' : ℂ ≃+* ℂ, (∀ c ∈ G, σ' (ψ c) = ψ c) → ∃ σ, Lifts G ψ σ σ'

def VarietiesSpecialise : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (G : Finset ℂ) (ψ : ℂ → ℂ), IsPeriodMatrix Ω → moduli Ω ⊆ G →
    IsSpecialisation G ψ → ∃ (Ω' : Mat g ℂ) (f : Mat (g + g) ℤ → Mat (g + g) ℤ), IsPeriodMatrix Ω' ∧
      (∀ β β', null Ω' β / null Ω' β' = ψ (null Ω β / null Ω β')) ∧
      (∀ φ, IsHom Ω Ω φ → IsHom Ω' Ω' (f φ)) ∧
      ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∃ γ : Mat (g + g) ℤ_[l], IsUnit γ ∧
        (∀ φ, IsHom Ω Ω φ →
          γ * φ.map (Int.cast : ℤ → ℤ_[l]) = (f φ).map (Int.cast : ℤ → ℤ_[l]) * γ) ∧
        ∀ σ σ', Lifts G ψ σ σ' → (∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ) →
          γ * tate l Ω σ = tate l Ω' σ' * γ

structure Specialisations (ι : ℂ ≃+* ℂ_[p]) (S : Set ℂ) where
  filter : Ultrafilter ℕ
  scale : ℕ → ℕ
  tendsto_scale : Tendsto scale filter atTop
  map : ℕ → ℂ → ℂ
  isSpecialisation : ∀ G : Finset ℂ, ↑G ⊆ algebraicOver S → ∀ᶠ j in filter, IsSpecialisation G (map j)
  m : ℕ
  free : Fin (m + 1) → ℂ
  free_mem : ∀ a, free a ∈ algebraicOver S
  independent : AlgebraicIndependent ℚ free
  map_free : ∀ᶠ j in filter, ∀ a, map j (free a) = free a
  isSmall : ∀ c ∈ algebraicOver S, ∀ C : ℕ, ∀ᶠ j in filter,
    ∃ D, D ^ C ≤ scale j ∧ IsSmall free D (map j c)
  commute : ∀ᶠ σ in decomposition ι, ∀ c ∈ algebraicOver S, ∀ᶠ j in filter,
    σ (map j c) = map j (σ c)

def Realises {G J k : Type} [Field k] [DecidableEq J] (ρ : J → G → Mat r k) (I : Set J) (c : G →₀ k)
    (i : J) (f : Module.End k (Mat r k)) : Prop :=
  ∀ i' ∈ I, ∀ X : Mat r k, X.trace = 0 →
    (c.sum fun γ a => a • (ρ i' γ * X * (ρ i' γ)⁻¹)) = if i' = i then f X else 0

variable (ι : ℂ ≃+* ℂ_[p])

def ConstantFieldIsSmall : Prop :=
  ∀ (S : Set ℂ) (Ψ : Specialisations ι S) (G : Finset ℂ), ↑G ⊆ algebraicOver S → ∀ᶠ j in Ψ.filter,
    ∀ σ : ℂ ≃+* ℂ, ∃ k, 0 < k ∧ k ≤ Ψ.scale j ∧ ∃ σ' ∈ decompositionSet G (Ψ.map j),
      ∀ c, IsAlgebraic ℚ c → σ' c = (σ ^ k) c

def MonodromyIsLarge : Prop :=
  ∀ (S : Set ℂ) (Ψ : Specialisations ι S) (G : Finset ℂ) (b r e l : ℕ) [Fact l.Prime]
    (κ : ℂ ≃+* ℂ_[l]) (B : Mat b ℂ) (R : Summand B r) (τ : ℂ ≃+* ℂ), p ≠ 2 → l ≠ 2 → 2 ≤ r →
    ↑G ⊆ algebraicOver S → IsPeriodMatrix B → IsInertial ι τ →
    (∀ c ∈ algebraicOver S, IsAlgebraic ℚ_[p] (ι c)) →
    (∀ i ≤ e, ⇑(τ ^ i) '' moduli B ⊆ algebraicOver S) → R.IsCyclotomic p → R.IsLocallyDense ι τ e →
    ∃ I ⊆ Set.Iic e, Ψ.free 0 ∉ algebraicOver (⋃ i ∈ Set.Iic e \ I, ⇑(τ ^ i) '' moduli B) ∧
      ∀ i ∈ I, ∀ f : Module.End ℂ_[l] (Mat r ℂ_[l]), (∀ X, (f X).trace = 0) → ∀ᶠ j in Ψ.filter,
        ∃ c : (ℂ ≃+* ℂ) →₀ ℂ_[l], Realises (fun i => shift τ i (R.rep κ)) I c i f ∧
          ∀ σ ∈ c.support, σ ∈ decompositionSet G (Ψ.map j) ∧ FixesAlgebraic σ ∧ ‖c σ‖ ≤ Ψ.scale j

end MainClauses.AnabelianReciprocity.ProP.Index
