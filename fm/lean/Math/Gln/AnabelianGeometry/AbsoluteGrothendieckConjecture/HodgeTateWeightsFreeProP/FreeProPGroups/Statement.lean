import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def freeBasisHoms : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (V : Subgroup F) (d : ℕ) (g : Fin d → V),
    IsOpen (V : Set F) → IsFreeProPBasis p V d g →
    (∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
      [T2Space P] [TotallyDisconnectedSpace P],
      (∀ N : Subgroup P, IsOpen (N : Set P) → N.Normal → ∃ k : ℕ, N.index = p ^ k) →
      ∀ a : Fin d → P, ∃! f : V →* P, Continuous f ∧ ∀ i, f (g i) = a i) ∧
    (∀ c : Fin d → ℤ_[p], ∃! f : V → ℤ_[p], IsContinuousPadicAddHom p f ∧ ∀ i, f (g i) = c i) ∧
    ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ → ∀ c : Fin d → ℂ_[p],
      ∃! φ : V → ℂ_[p], φ ∈ crossedHomSubmodule p V ψ ∧ ∀ i, φ (g i) = c i

def kernelModPowFree : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (x y : F), isFreeProPOnPair p F x y →
    ∀ δ : F →* Multiplicative ℤ_[p], Continuous δ →
      (IsUnit (Multiplicative.toAdd (δ x)) ∨ IsUnit (Multiplicative.toAdd (δ y))) →
      ∀ m : ℕ, IsOpen (kerModPPow p δ m : Set F) ∧
        ∃ g : Fin (p ^ m + 1) → kerModPPow p δ m, IsFreeProPBasis p (kerModPPow p δ m) (p ^ m + 1) g

def foxMatricesAction : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (x y : F) (ρ : H0 →* MulAut F), isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (d : ℕ) (g : Fin d → V),
      IsOpen (V : Set F) → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → ∀ hK : actionPreservesSubgroup p ρ H V,
      IsFreeProPBasis p V d g →
      ∃ (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
        (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p d)),
        AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.isSemilinearModuleData p H a U ∧
        (∀ σ : H0, ∀ hσ : (σ : padicInertiaSubgroup p) ∈ H, ∀ f : V → ℤ_[p], IsContinuousPadicAddHom p f → ∀ i,
          f ⟨ρ σ (g i : F), (hK σ hσ (g i : F)).2 (g i).2⟩ = ∑ j, a σ i j * f (g j)) ∧
        ∀ σ : H0, ∀ hσ : (σ : padicInertiaSubgroup p) ∈ H, ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
          ∀ φ ∈ crossedHomSubmodule p V ψ, ∀ j,
            φ ⟨ρ σ (g j : F), (hK σ hσ (g j : F)).2 (g j).2⟩ =
              ∑ i, φ (g i) * AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalPadicIntSeries p (fun k => (ψ (g k) : ℂ_[p]) - 1) (U σ i j)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
