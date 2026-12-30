import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.F
open Multiplicative
def Z2 : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ c : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* (M ≃ₐ[K] M), ¬ Function.Injective c
def CommutingProPIsProcyclic : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ (c : Multiplicative ℤ_[p] →ₜ* (M ≃ₐ[K] M)) (P : Subgroup (M ≃ₐ[K] M)), c ≠ 1 → IsClosed (P : Set (M ≃ₐ[K] M)) →
  (∀ g ∈ P, (∀ t, Commute g (c t)) ∧ ∀ V : OpenNormalSubgroup (M ≃ₐ[K] M), ∃ k, g ^ p ^ k ∈ V) → ∃ g, P = (Subgroup.zpowers g).topologicalClosure
end ProPGrothendieck.RestrictedRamification.F
