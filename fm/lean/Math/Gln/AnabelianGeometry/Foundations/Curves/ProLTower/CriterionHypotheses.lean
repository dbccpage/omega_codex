import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.CriterionStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

def TowerCriterionHypotheses (p l : ℕ) (K k F A : Type) [Field K] [Field k] [Algebra K k] [Field F] [Algebra k F]
    [Field A] [Algebra F A] (G : Type) [Group G] (d : G →* (k ≃ₐ[K] k))
    (ρ : G →* RingAut (TT k A F l)) : Prop :=
  l ≠ p ∧ (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ PadicSections.G.twBase k F A l ∧
    (∀ (g : G) (c : k), ρ g (cT A l c) = cT A l (d g c)) ∧
    (∀ g : G, d g = 1 → ∀ x : F, ρ g (aT k A l x) = aT k A l x) ∧
    (∃ J₀ : Finset (TT k A F l), ∀ σ : RingAut (TT k A F l),
        (∀ x : F, σ (aT k A l x) = aT k A l x) → (∀ y ∈ J₀, σ y = y) → ∃ g : G, d g = 1 ∧ ρ g = σ) ∧
    (∀ J : Finset (TT k A F l), ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
      ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : G, d g = σ ∧ ∀ x ∈ J, ρ g x = x)

def TowerLevelIsFunctionField : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F : Type) [Field F] [Algebra k F] (A : Type) [Field A]
    [Algebra F A] (G : Type) [Group G] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut (TT k A F l)),
    TowerCriterionHypotheses p l K k F A G d ρ → ∀ J : Finset (TT k A F l), letI : Algebra k (TT k A F l) := towerConstAlgebra l;
    B.IsFunField k (fx k ρ (Sab d ρ (J : Set (TT k A F l))))

def LevelIndexPrimePower : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F : Type) [Field F] [Algebra k F] (A : Type) [Field A]
    [Algebra F A] (G : Type) [Group G] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut (TT k A F l)),
    TowerCriterionHypotheses p l K k F A G d ρ → ∀ J : Finset (TT k A F l), letI : Algebra k (TT k A F l) := towerConstAlgebra l;
    ∃ a : ℕ, (Sab d ρ (J : Set (TT k A F l))).relIndex d.ker = l ^ a

def LevelParametersPreserved : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F : Type) [Field F] [Algebra k F] (A : Type) [Field A]
    [Algebra F A] (G : Type) [Group G] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut (TT k A F l)),
    TowerCriterionHypotheses p l K k F A G d ρ → ∀ J : Finset (TT k A F l), letI : Algebra k (TT k A F l) := towerConstAlgebra l;
    ∀ (hle : fx k ρ (Sab d ρ ∅) ≤ fx k ρ (Sab d ρ (J : Set (TT k A F l))))
      (W : B.HPlace k (fx k ρ (Sab d ρ (J : Set (TT k A F l))))) (V : B.HPlace k (fx k ρ (Sab d ρ ∅)))
      (t : fx k ρ (Sab d ρ ∅)),
      W.1.comap (IntermediateField.inclusion hle).toRingHom = V.1 → B.IsUnif V t →
        B.IsUnif W (IntermediateField.inclusion hle t)

def LevelKummerClause : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F : Type) [Field F] [Algebra k F] (A : Type) [Field A]
    [Algebra F A] (G : Type) [Group G] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut (TT k A F l)),
    TowerCriterionHypotheses p l K k F A G d ρ → ∀ J : Finset (TT k A F l), letI : Algebra k (TT k A F l) := towerConstAlgebra l;
    ∀ (f : fx k ρ (Sab d ρ (J : Set (TT k A F l)))) (D : B.HDiv k (fx k ρ (Sab d ρ (J : Set (TT k A F l))))),
      f ≠ 0 → B.IsDivOf k (fx k ρ (Sab d ρ (J : Set (TT k A F l)))) f (l • D) →
        ∃ y : TT k A F l, y ^ l = (f : TT k A F l)

end PadicSections.G.Mv
