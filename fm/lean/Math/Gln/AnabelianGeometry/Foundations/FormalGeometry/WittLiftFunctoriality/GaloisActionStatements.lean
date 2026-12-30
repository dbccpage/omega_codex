import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.GaloisModelExistence
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.IntegralClosure

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfGalS

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

def LiftedRingHomExt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k)
    (Fb : Polynomial (Polynomial k)) (B : Type) [CommRing B] (f g : LevelAdjoinRootRing om q κ Fs Fb →+* B),
    (∀ c : WittLevelRing om q κ, f (algebraMap _ _ c) = g (algebraMap _ _ c)) →
    f (yk om q κ Fs Fb) = g (yk om q κ Fs Fb) → f (levelAdjoinedRoot om q κ Fs Fb) = g (levelAdjoinedRoot om q κ Fs Fb) → f = g

def TruncatedWittRingHomExt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p) (q κ : ℕ),
    q = Nat.card k → ∀ (B : Type) [CommRing B], (p : B) = 0 → ∀ f g : WittLevelRing om q κ →+* B,
    (∀ a : k, f (Ideal.Quotient.mk _ (tk om q a)) = g (Ideal.Quotient.mk _ (tk om q a))) → f = g

def FrobeniusLiftCongruence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p) (q κ : ℕ),
    q = Nat.card k → ∀ (Fs : Finset k) (Fb : Polynomial (Polynomial k))
    (si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb), IsFrobeniusLift om q κ Fs Fb si →
    ∀ a, ∃ c, si a - a ^ q = (p : LevelAdjoinRootRing om q κ Fs Fb) * c

def ReductionOfLiftedPolynomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] (om : TeichmullerMapData k p)
    (q κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (y th : K)
    (rd : LevelAdjoinRootRing om q κ Fs Fb →+* K), rd (yk om q κ Fs Fb) = y → rd (levelAdjoinedRoot om q κ Fs Fb) = th →
    (∀ a : k, rd (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k K a) →
    ∀ P : MvPolynomial (Fin 3) k, rd (hk om q κ Fs Fb P) = MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] P

def ActEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    ∀ (hf : Facts om q Fs Fb) (rd : ∀ κ, LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K),
    (∀ κ a, rd κ (Classical.choose (hf.2 (κ + 1)) a) = rd (κ + 1) a) →
    (∀ κ, rd κ (yk om q (κ + 1) Fs Fb) = y) → (∀ κ, rd κ (levelAdjoinedRoot om q (κ + 1) Fs Fb) = th) →
    (∀ κ (a : k), rd κ (algebraMap (WittLevelRing om q (κ + 1)) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k K a) →
    (∀ κ a, rd κ a = 0 ↔ a ∈ Ideal.span {(p : LevelAdjoinRootRing om q (κ + 1) Fs Fb)}) →
    (∀ κ, Set.range (rd κ) = {z | ∃ o ∈ integralClosure (Algebra.adjoin k {y}) K, ∃ m : ℕ,
      z = (o : K) / LinearFactorProduct₃ y Fs ^ m}) →
    ∃ act : ∀ κ, (K ≃ₐ[IntermediateField.adjoin k {y}] K) →*
        (LevelAdjoinRootRing om q κ Fs Fb ≃ₐ[WittLevelRing om q κ] LevelAdjoinRootRing om q κ Fs Fb),
      ∀ κ de, act (κ + 1) de (yk om q (κ + 1) Fs Fb) = yk om q (κ + 1) Fs Fb ∧
        (∀ a, act (κ + 1) de ((LevelFrobeniusLiftData om hf (κ + 1)).si a) = (LevelFrobeniusLiftData om hf (κ + 1)).si (act (κ + 1) de a)) ∧
        (∀ a, rd κ (act (κ + 1) de a) = de (rd κ a)) ∧
        ∀ a, Classical.choose (hf.2 κ) (act (κ + 1) de a) = act κ de (Classical.choose (hf.2 κ) a)

end GeoOfGalS
end G
end PadicSections
