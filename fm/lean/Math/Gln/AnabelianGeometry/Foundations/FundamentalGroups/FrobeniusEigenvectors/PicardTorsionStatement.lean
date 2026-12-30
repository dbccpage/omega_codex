import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CharacterDatum
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

namespace PadicSections
namespace G

open B

def PicZeroFrobeniusEigenvectorBound : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    ∀ (hd : PlaceDegreeAutInvariant.{0}) (q : ℕ) (s : ConstantPreservingAut₃ k F), (∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d) →
      (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q) →
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
      ({y : PicardZero k F | PicardZero.push hd s y = y}.Finite ∧
        ∀ n : ℕ, (n : k) ≠ 0 → ∀ x : Pic0Tors k F n, Pic0Tors.push hd s n x = q • x →
          Nat.card {y : PicardZero k F // PicardZero.push hd s y = y} • x = 0)

end G
end PadicSections

end
