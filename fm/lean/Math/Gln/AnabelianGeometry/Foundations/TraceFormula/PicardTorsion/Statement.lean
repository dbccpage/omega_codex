import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceFormula

def TraceFormulaModPrimePower : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → B.IsFunField k F →
    ∀ (hd : B.PlaceDegreeAutInvariant.{0}) (Q : ℕ) (s : B.ConstantPreservingAut₃ k F),
      (∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d) →
      (∀ a : k, s.σ (algebraMap k F a) = algebraMap k F a ^ Q) →
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
      ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
      ∀ (M : Type) [AddCommGroup M] [Module (ZMod (l ^ c)) M] (e : M ≃+ B.Pic0Tors k F (l ^ c))
        (T : M →ₗ[ZMod (l ^ c)] M),
        (∀ x : M, T (e.symm (B.Pic0Tors.push hd s (l ^ c) (e x))) = Q • x) →
        {V : B.HPlace k F | B.HPlace.push s V = V}.Finite ∧
        ((Nat.card {V : B.HPlace k F // B.HPlace.push s V = V} : ℕ) : ZMod (l ^ c)) =
          1 + (Q : ZMod (l ^ c)) - LinearMap.trace (ZMod (l ^ c)) M T

end FrobeniusTraceFormula
end G
end PadicSections
