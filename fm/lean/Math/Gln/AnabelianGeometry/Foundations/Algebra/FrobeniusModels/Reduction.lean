import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open Polynomial KummerReductionSourceData TruncatedWittModel

def RdK : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ), q = Nat.card k → ∀ κ : ℕ,
    ∃ rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K,
      rd (yk om q (κ + 1) Fs Fb) = y ∧ rd (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th ∧
      (∀ a : k, rd (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
        algebraMap k K a) ∧
      (∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)}) ∧
      Set.range rd = (Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K) ∧
      ∀ (i : ℕ) (a : LevelAdjoinRootRing om q (κ + 1) Fs Fb), (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb) ^ i * a = 0 →
        ∃ c, a = (p : LevelAdjoinRootRing om q (κ + 1) Fs Fb) ^ (κ + 1 - i) * c

end WittFunctionFieldModel
end G
end PadicSections
