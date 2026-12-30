import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Defs

namespace PadicSections
namespace G

section
variable {ι D P : Type} [Group D] [TopologicalSpace D] [Group P] [TopologicalSpace P]

def PrimaryInducedCuspPrincipal (l : ℕ) (c : ι → D) : Prop :=
  ∀ (N : Subgroup D) [N.Normal], IsOpen (N : Set D) → ∀ k : ℕ,
    ∃ (N'' : Subgroup D) (hN : N'' ≤ N), N''.Normal ∧ IsOpen (N'' : Set D) ∧
      ∀ (B : Type) [AddCommGroup B] [Finite B], (∀ x : B, (l ^ k) • x = 0) →
        ∀ f : D → InducedCosetFunctions D N'' B, Continuous f →
          IsCrossedHomThrough (MonoidHom.id D) f → (∀ i, IsPrincipalCrossedHomAt (MonoidHom.id D) f (c i)) →
            IsPrincipalCrossedHom (MonoidHom.id D) (fun g => inducedFiberSum hN (f g))

def PrimaryInducedAugmentationValues (l : ℕ) (π : P →* D) (de : P) (cp : ι → P) : Prop :=
  ∀ (N : Subgroup D) [N.Normal], IsOpen (N : Set D) → ∀ (k : ℕ) (B : Type) [AddCommGroup B]
    [Finite B], (∀ x : B, (l ^ k) • x = 0) → ∀ (x : InducedCosetFunctions D N B),
    (∃ f : P → InducedCosetFunctions D N B, Continuous f ∧ IsCrossedHomThrough π f ∧ (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧
      f de = x) ↔ x ∈ AddSubgroup.closure {x : InducedCosetFunctions D N B | ∃ g : D, ∃ m, x = g • m - m}

def PrimaryInducedCuspRealization (l : ℕ) (π : P →* D) (cp : ι → P) : Prop :=
  ∀ (N : Subgroup D) [N.Normal], IsOpen (N : Set D) → ∀ (k : ℕ) (B : Type) [AddCommGroup B]
    [Finite B], (∀ x : B, (l ^ k) • x = 0) → ∀ (y : ι → InducedCosetFunctions D N B),
    ∃ f : P → InducedCosetFunctions D N B, Continuous f ∧ IsCrossedHomThrough π f ∧
      ∀ i, ∃ m, f (cp i) - y i = π (cp i) • m - m

end

section
variable {D A : Type} [Group D] [TopologicalSpace D] [AddCommGroup A] [DistribMulAction D A]
  [TopologicalSpace A]

def FactorsThroughPrimaryInduced (l : ℕ) (L : FiniteModuleLimit D A) : Prop :=
  ∀ a, ∃ (N : Subgroup D) (_ : N.Normal) (k : ℕ), IsOpen (N : Set D) ∧
    ∀ (N'' : Subgroup D) (hN : N'' ≤ N), N''.Normal → IsOpen (N'' : Set D) →
      ∃ (b : L.I) (h : a ≤ b) (B : Type) (_ : AddCommGroup B) (_ : Finite B)
        (u : L.X b →+ InducedCosetFunctions D N'' B) (w : InducedCosetFunctions D N B →+ L.X a),
        (∀ x : B, (l ^ k) • x = 0) ∧ (∀ (g : D) x, u (g • x) = g • u x) ∧
        (∀ (g : D) x, w (g • x) = g • w x) ∧
        ∀ x, L.t a b h x = w (inducedFiberSum hN (u x))

end

def PrimaryLevelCuspPrincipal : Prop :=
  ∀ (l : ℕ) (ι D A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (c : ι → D) (L : FiniteModuleLimit D A),
    FactorsThroughPrimaryInduced l L → PrimaryInducedCuspPrincipal l c → CuspPrincipalAtLevels c L

def PrimaryLevelAugmentation : Prop :=
  ∀ (l : ℕ) (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (de : P) (cp : ι → P) (L : FiniteModuleLimit D A),
    Continuous π → FactorsThroughPrimaryInduced l L → PrimaryInducedAugmentationValues l π de cp → ValuesInAugmentationAtLevels π de cp L ∧ AugmentationAttainedAtLevels π de cp L

def PrimaryLevelCuspRealization : Prop :=
  ∀ (l : ℕ) (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (cp : ι → P) (L : FiniteModuleLimit D A),
    Continuous π → FactorsThroughPrimaryInduced l L → PrimaryInducedCuspRealization l π cp → CuspRealizationAtLevels π cp L

end G
end PadicSections
