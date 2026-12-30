import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Defs

namespace PadicSections
namespace G

section
variable {ι D P : Type} [Group D] [TopologicalSpace D] [Group P] [TopologicalSpace P]

def InducedCuspPrincipal (c : ι → D) : Prop :=
  ∀ (N : Subgroup D) [N.Normal], IsOpen (N : Set D) → ∀ e : ℕ,
    ∃ (N'' : Subgroup D) (hN : N'' ≤ N), N''.Normal ∧ IsOpen (N'' : Set D) ∧
      ∀ (B : Type) [AddCommGroup B] [Finite B], (∀ x : B, e • x = 0) →
        ∀ f : D → InducedCosetFunctions D N'' B, Continuous f →
          IsCrossedHomThrough (MonoidHom.id D) f → (∀ i, IsPrincipalCrossedHomAt (MonoidHom.id D) f (c i)) →
            IsPrincipalCrossedHom (MonoidHom.id D) (fun g => inducedFiberSum hN (f g))

def InducedAugmentationValues (π : P →* D) (de : P) (cp : ι → P) : Prop :=
  ∀ (N : Subgroup D) [N.Normal], IsOpen (N : Set D) → ∀ (B : Type) [AddCommGroup B] [Finite B]
    (x : InducedCosetFunctions D N B),
    (∃ f : P → InducedCosetFunctions D N B, Continuous f ∧ IsCrossedHomThrough π f ∧ (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧
      f de = x) ↔ x ∈ AddSubgroup.closure {x : InducedCosetFunctions D N B | ∃ g : D, ∃ m, x = g • m - m}

def InducedCuspRealization (π : P →* D) (cp : ι → P) : Prop :=
  ∀ (N : Subgroup D) [N.Normal], IsOpen (N : Set D) → ∀ (B : Type) [AddCommGroup B] [Finite B]
    (y : ι → InducedCosetFunctions D N B),
    ∃ f : P → InducedCosetFunctions D N B, Continuous f ∧ IsCrossedHomThrough π f ∧
      ∀ i, ∃ m, f (cp i) - y i = π (cp i) • m - m

end

section
variable {D A : Type} [Group D] [TopologicalSpace D] [AddCommGroup A] [DistribMulAction D A]
  [TopologicalSpace A]

def FactorsThroughInduced (L : FiniteModuleLimit D A) : Prop :=
  ∀ a, ∃ (N : Subgroup D) (_ : N.Normal) (e : ℕ), IsOpen (N : Set D) ∧
    ∀ (N'' : Subgroup D) (hN : N'' ≤ N), N''.Normal → IsOpen (N'' : Set D) →
      ∃ (b : L.I) (h : a ≤ b) (B : Type) (_ : AddCommGroup B) (_ : Finite B)
        (u : L.X b →+ InducedCosetFunctions D N'' B) (w : InducedCosetFunctions D N B →+ L.X a),
        (∀ x : B, e • x = 0) ∧ (∀ (g : D) x, u (g • x) = g • u x) ∧
        (∀ (g : D) x, w (g • x) = g • w x) ∧
        ∀ x, L.t a b h x = w (inducedFiberSum hN (u x))

end

def LevelCuspPrincipalOfInduced : Prop :=
  ∀ (ι D A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (c : ι → D) (L : FiniteModuleLimit D A),
    FactorsThroughInduced L → InducedCuspPrincipal c → CuspPrincipalAtLevels c L

def LevelAugmentationOfInduced : Prop :=
  ∀ (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (de : P) (cp : ι → P) (L : FiniteModuleLimit D A),
    Continuous π → FactorsThroughInduced L → InducedAugmentationValues π de cp → ValuesInAugmentationAtLevels π de cp L ∧ AugmentationAttainedAtLevels π de cp L

def LevelCuspRealizationOfInduced : Prop :=
  ∀ (ι D P A : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup A] [DistribMulAction D A]
    [TopologicalSpace A] (π : P →* D) (cp : ι → P) (L : FiniteModuleLimit D A),
    Continuous π → FactorsThroughInduced L → InducedCuspRealization π cp → CuspRealizationAtLevels π cp L

end G
end PadicSections
