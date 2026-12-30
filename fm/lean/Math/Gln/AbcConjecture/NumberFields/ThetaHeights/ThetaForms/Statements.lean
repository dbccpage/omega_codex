module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.Hypotheses

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def ModularFinite (g M : ℕ) : Prop :=
  ∃ s : Finset (BaseRing g), (modularRing g M : Set (BaseRing g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))) (s : Set (BaseRing g))

def ModularTranscendence (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (modularRing g M) ≤ Fintype.card (BaseIndex g)

def ModularGraded (g M : ℕ) : Prop :=
  ∀ F ∈ modularRing g M, ∃ (D : ℕ) (G : ℕ → BaseRing g),
    (∀ d, G d ∈ modularRing g M ∧ IsFormOfDegree d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def ModularBoundedIntegral (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → BaseRing g) (P : BaseRing g),
    (∀ i, F i ∈ modularRing g M ∧ IsFormOfDegree k (F i)) → 0 < k → P ∈ modularRing g M →
    IsFormOfDegree (k * T) P → (∃ C : ℝ, ∀ x : baseOpen g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def ModularRational (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → BaseRing g), (∀ i, F i ∈ modularRing g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {levelRoot M}) F → LinearIndependent ℂ F

def ModularFacts : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    ModularFinite g M ∧ ModularTranscendence g M ∧ ModularGraded g M ∧ ModularBoundedIntegral g M ∧
      ModularRational g M

def ModularFactsAt (g M : ℕ) : Prop :=
  ModularFinite g M ∧ ModularTranscendence g M ∧ ModularGraded g M ∧ ModularBoundedIntegral g M ∧
    ModularRational g M

end AbcNumberFields.ThetaHeights
