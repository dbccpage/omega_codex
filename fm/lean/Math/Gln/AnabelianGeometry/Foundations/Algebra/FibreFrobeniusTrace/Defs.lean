import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsDefs

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

def PtsHom : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ q : ℕ, q = Nat.card k →
    ∀ κ : ℕ, 1 ≤ κ → ∀ Q : ℕ, (∃ n, 1 ≤ n ∧ Q = q ^ n) →
    ∃ e : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) Q ≃
        {χ : LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k //
          (∀ a : k, χ (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) =
            algebraMap k (AlgebraicClosure k) a) ∧
          χ (yk om q κ Fs Fb) ^ Q = χ (yk om q κ Fs Fb) ∧
          χ (levelAdjoinedRoot om q κ Fs Fb) ^ Q = χ (levelAdjoinedRoot om q κ Fs Fb)},
      ∀ (x : Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) Q) (P : MvPolynomial (Fin 3) k),
        (x : Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k).2
          (resid (x : Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k).1
            (MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] P)) = (e x).1 (hk om q κ Fs Fb P)

end FibPtsDefs
end G
end PadicSections
