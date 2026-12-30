import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

section D

variable {K k F A : Type} [Field K] [Field k] [Algebra K k] [Field F] [Algebra k F] [Field A] [Algebra F A]

abbrev towerConstAlgebra (l : ℕ) : Algebra k (TT k A F l) :=
  ((algebraMap F (TT k A F l)).comp (algebraMap k F)).toAlgebra

def towerPairOfHom {F' A' : Type} [Field F'] [Algebra k F'] [Field A'] [Algebra F' A'] (l : ℕ)
    (F₀ : Subfield F) (F₀' : Subfield F') (d : PiG k A l F₀ →* (k ≃ₐ[K] k))
    (φ : PiG k A l F₀ →* PiG k A' l F₀') : T2 K k where
  T := TT k A F l
  T' := TT k A' F' l
  iT := towerConstAlgebra l
  iT' := towerConstAlgebra l
  Pg := PiG k A l F₀
  d := d
  ρ := (PiG k A l F₀).subtype
  ρ' := (PiG k A' l F₀').subtype.comp φ

end D

def ConstantActionExists₂ : Prop :=
  ∀ (K : Type) [Field K] (k : Type) [Field k] [Algebra K k] [Algebra.IsAlgebraic K k]
    (F : Type) [Field F] [Algebra k F] (F₀ : Subfield F) (A : Type) [Field A] [Algebra F A] (l : ℕ),
    IsAlgClosed k → ZarhinThetaJacobians.Kf (k := k) K F₀ →
    ∃ d : PiG k A l F₀ →* (k ≃ₐ[K] k), ∀ (g : PiG k A l F₀) (c : k),
      (g : RingAut (TT k A F l)) (cT A l c) = cT A l (d g c)

def SourceTowerAdmissible : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'], l ≠ p →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → PadicSections.G.twBase k F A l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ →
  ∀ (d : PiG k A l F₀ →* (k ≃ₐ[K] k)), (∀ (g : PiG k A l F₀) (c : k),
      (g : RingAut (TT k A F l)) (cT A l c) = cT A l (d g c)) →
  ∀ φ : PiG k A l F₀ →* PiG k A' l F₀', IsUnramifiedCurveTower l (towerPairOfHom l F₀ F₀' d φ).d (towerPairOfHom l F₀ F₀' d φ).ρ

def TargetTowerAdmissible : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'], l ≠ p →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
  ∀ (d : PiG k A l F₀ →* (k ≃ₐ[K] k)), (∀ (g : PiG k A l F₀) (c : k),
      (g : RingAut (TT k A F l)) (cT A l c) = cT A l (d g c)) →
  ∀ φ : PiG k A l F₀ →* PiG k A' l F₀', OvG A A' l φ → OpG A A' l φ →
    IsUnramifiedCurveTower l (towerPairOfHom l F₀ F₀' d φ).d (towerPairOfHom l F₀ F₀' d φ).ρ'

def TargetBaseGenusNonIsotrivial : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k] (F F' : Type) [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (F₀ : Subfield F) (F₀' : Subfield F') (A A' : Type) [Field A] [Algebra F A]
    [Field A'] [Algebra F' A'] (g' : ℕ), l ≠ p →
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → PadicSections.G.twBase k F A l → PadicSections.G.twBase k F' A' l →
    ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' → IsGenus k F' g' → 2 ≤ g' → IsNonIsotrivial k F' →
  ∀ (d : PiG k A l F₀ →* (k ≃ₐ[K] k)), (∀ (g : PiG k A l F₀) (c : k),
      (g : RingAut (TT k A F l)) (cT A l c) = cT A l (d g c)) →
  ∀ φ : PiG k A l F₀ →* PiG k A' l F₀', OvG A A' l φ → OpG A A' l φ →
    (∃ g'' ≥ 2, IsGenus k (fx k (towerPairOfHom l F₀ F₀' d φ).ρ' (Sab (towerPairOfHom l F₀ F₀' d φ).d (towerPairOfHom l F₀ F₀' d φ).ρ' ∅)) g'') ∧
      IsNonIsotrivial k (fx k (towerPairOfHom l F₀ F₀' d φ).ρ' (Sab (towerPairOfHom l F₀ F₀' d φ).d (towerPairOfHom l F₀ F₀' d φ).ρ' ∅))

end PadicSections.G.Mv
