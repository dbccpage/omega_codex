import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

def TowerActionCriterion : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F : Type) [Field F] [Algebra k F] (A : Type) [Field A]
    [Algebra F A], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    PadicSections.G.twBase k F A l →
  ∀ (G : Type) [Group G] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut (TT k A F l)),
    (∀ (g : G) (c : k), ρ g (cT A l c) = cT A l (d g c)) →
    (∀ g : G, d g = 1 → ∀ x : F, ρ g (aT k A l x) = aT k A l x) →
    (∃ J₀ : Finset (TT k A F l), ∀ σ : RingAut (TT k A F l),
        (∀ x : F, σ (aT k A l x) = aT k A l x) → (∀ y ∈ J₀, σ y = y) → ∃ g : G, d g = 1 ∧ ρ g = σ) →
    (∀ J : Finset (TT k A F l), ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
      ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : G, d g = σ ∧ ∀ x ∈ J, ρ g x = x) →
    @IsUnramifiedCurveTower K k (TT k A F l) G _ _ _ _ (towerConstAlgebra l) _ l d ρ

def ConstantAutomorphismLift : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F : Type) [Field F] [Algebra k F] (F₀ : Subfield F)
    (A : Type) [Field A] [Algebra F A], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
    PadicSections.G.twBase k F A l → ZarhinThetaJacobians.Kf (k := k) K F₀ →
  ∀ J : Finset (TT k A F l), ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
    ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : PiG k A l F₀,
      (∀ c : k, (g : RingAut (TT k A F l)) (cT A l c) = cT A l (σ c)) ∧
      ∀ x ∈ J, (g : RingAut (TT k A F l)) x = x

end PadicSections.G.Mv
