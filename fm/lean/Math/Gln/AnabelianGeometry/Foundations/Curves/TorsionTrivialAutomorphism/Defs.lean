import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

namespace PadicSections
namespace G

open PadicSections.B

def e2OverK {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) : Prop :=
  ∀ a : k, s.σ (algebraMap k F a) = algebraMap k F a

def e2PicTriv {k F : Type} [Field k] [Field F] [Algebra k F] (l : ℕ) (s : ConstantPreservingAut₃ k F) : Prop :=
  ∀ (c : ℕ) (x : Pic0Tors k F (l ^ c)), Pic0Tors.push placeDegreeAutInvariant_holds s (l ^ c) x = x

def kAutPow {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (n : ℕ) : F ≃+* F :=
  s.σ ^ n

def e2PowK {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) : ℕ → ConstantPreservingAut₃ k F
  | 0 => ⟨RingEquiv.refl F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩
  | n + 1 => ⟨(e2PowK s n).σ.trans s.σ, fun c => by
      obtain ⟨c1, h1⟩ := (e2PowK s n).keep c
      obtain ⟨c2, h2⟩ := s.keep c1
      exact ⟨c2, by simp [h1, h2]⟩, fun c => by
      obtain ⟨c1, h1⟩ := s.keep_symm c
      obtain ⟨c2, h2⟩ := (e2PowK s n).keep_symm c1
      exact ⟨c2, by simp [h1, h2]⟩⟩

def FunctionFieldAutFiniteOrder : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ),
    IsFunField k F → IsGenus k F g → 2 ≤ g → ∀ s : ConstantPreservingAut₃ k F, e2OverK s →
      ∃ n : ℕ, 0 < n ∧ ∀ y : F, (e2PowK s n).σ y = y

def TorsionTrivialAutPrimeOrderCase : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ) (l r : ℕ),
    IsFunField k F → IsGenus k F g → 2 ≤ g → l.Prime → (l : k) ≠ 0 → r.Prime →
    ∀ s : ConstantPreservingAut₃ k F, e2OverK s → e2PicTriv l s → (∀ y : F, (e2PowK s r).σ y = y) →
      ∀ y : F, s.σ y = y

def AutTrivialOnTorsionIsIdentity : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℤ) (l : ℕ),
    IsFunField k F → IsGenus k F g → 2 ≤ g → l.Prime → (l : k) ≠ 0 →
    ∀ s : ConstantPreservingAut₃ k F, e2OverK s → e2PicTriv l s → ∀ y : F, s.σ y = y

end G
end PadicSections
