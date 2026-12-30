import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part18

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
def RamifiedPointExists : Prop := T1.ForallSurfaceTower fun p _ X => ∀ U l, X.IsRamifiedLayerDegreeP U → l.Prime → l ≠ p → ∃ (O : OpenSubgroup X.P) (W : _) (s : _) (k : ℕ), O.toSubgroup ≤ U.toSubgroup ∧ (∃ N, IsOpenNormalOfPrimePowerIndex l N ∧ N ≤ O.toSubgroup.subgroupOf U.toSubgroup) ∧ CurveTowers.G.IsSpecialFibrePoint₂ p X.v W ∧ CurveTowers.G.IsParameterAt (fx (Qb p) X.T.af O) W s ∧
  ∀ j : ℕ, ∃ (y : X.T.KK) (a : ℤ) (e : Qb p), y ^ l ^ j ∈ fx (Qb p) X.T.af O ∧ W.valuation (e • y ^ l ^ j) = W.valuation s ^ a ∧ ¬ (l : ℤ) ^ k ∣ a
def H9 : Prop := ∀ (F : Type) [Field F] (L : Subfield F) (σ : RingAut F) (l j : ℕ) (y : F), l.Prime → (∀ z, ∃ m ≠ 0, (σ ^ m) z = z) → (∀ z ∈ L, σ z ∈ L) → y ≠ 0 → y ^ l ^ j ∈ L → σ y / y ∈ L →
  (∀ k, ∃ z ∈ L, ∀ m : ℕ, (σ ^ m) z = z → l ^ k ∣ m) → ∃ g ∈ L, g ≠ 0 ∧ σ (g * y) = g * y
def RamifiedPointImplications : Prop := (InertiaProPTameLayersGood → VanishingCycleExists → RamifiedPointExists) ∧ (FixedClassOrdersAtSpecialPoint → RamifiedPointExists → H9 → TwistInfiniteOrder)
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
