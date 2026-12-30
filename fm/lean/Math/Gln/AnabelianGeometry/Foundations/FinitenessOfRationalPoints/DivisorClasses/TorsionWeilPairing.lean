import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

universe u

namespace PadicSections
namespace B

def PicZeroDivisible : Prop :=
  ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F], IsFunField K F →
    ∀ n : ℕ, 1 ≤ n → ∀ x : PicardZero K F, ∃ y, n • y = x

def PicZeroTorsionRank : Prop :=
  ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F], IsFunField K F →
    ∀ g : ℕ, IsGenus K F g → ∀ N : ℕ, 1 ≤ N → (N : K) ≠ 0 →
      Nonempty (Pic0Tors K F N ≃+ (Fin (2 * g) → ZMod N))

def WeilPairingPerfect : Prop :=
  ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F], IsFunField K F →
    ∀ N : ℕ, 1 ≤ N → (N : K) ≠ 0 →
    ∃ e : Pic0Tors K F N →+ (Pic0Tors K F N →+ Additive Kˣ),
      (∀ x y, (Additive.toMul (e x y)) ^ N = 1) ∧ (∀ x, e x x = 0) ∧
      (∀ x, (∀ y, e x y = 0) → x = 0) ∧
      ∀ (s : ConstantPreservingAut₃ K F) (x y : Pic0Tors K F N),
        algebraMap K F ((Additive.toMul
          (e (Pic0Tors.push placeDegreeAutInvariant_holds s N x) (Pic0Tors.push placeDegreeAutInvariant_holds s N y)) :
            Kˣ) : K) = s.σ (algebraMap K F ((Additive.toMul (e x y) : Kˣ) : K))

def KummerPicZeroDivisibleClassesFinite : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E F : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    [Field F] [Algebra E F], IsFunField E F →
    (⋂ a : ℕ, Set.range fun y : PicardZero E F => (p ^ a) • y).Finite

end B
end PadicSections
