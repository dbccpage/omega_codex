import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.CharacteristicZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.ComparisonOfDefinitions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace PadicSections
namespace K

def DivisibleGroupTorsionCard : Prop := ∀ (A : Type) [AddCommGroup A] (T : ℕ → AddSubgroup A) (e : ℕ),
  (∀ (n : ℕ) (x : A), x ∈ T n ↔ n • x = 0) → (∀ n : ℕ, 1 ≤ n → ∀ x : A, ∃ y : A, n • y = x) →
  (∀ p : ℕ, p.Prime → Finite (T p) ∧ Nat.card (T p) = p ^ e) →
  ∀ N : ℕ, 1 ≤ N → Finite (T N) ∧ Nat.card (T N) = N ^ e

def PicZeroPrimeTorsionUpperBound : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F], B.IsFunField k F → ∀ p : ℕ, p.Prime →
    Nat.card (B.Pic0Tors k F p) ≤ p ^ (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F)

def PicZeroPrimeTorsionLowerBound : Prop := ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F], B.IsFunField k F → Cardinal.mk k ≤ Cardinal.continuum →
    ∀ p : ℕ, p.Prime → p ^ (2 * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F) ≤ Nat.card (B.Pic0Tors k F p)

def AlgebraicOverRatCardLeContinuum : Prop := ∀ (k : Type) [Field k], PadicSections.V.IsAlgebraicOverRat k →
  Cardinal.mk k ≤ Cardinal.continuum

def PicZeroTorsionCardAlgebraicOverRat : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  PadicSections.V.IsAlgebraicOverRat k → B.IsFunField k F → ∀ g : ℕ, B.IsGenus k F g → ∀ N : ℕ, 1 ≤ N →
    (N : k) ≠ 0 → Finite (B.Pic0Tors k F N) ∧ Nat.card (B.Pic0Tors k F N) = N ^ (2 * g)

theorem picZeroTorsionCardAlgebraicOverRat_of_bounds (hG : DivisibleGroupTorsionCard) (hU : PicZeroPrimeTorsionUpperBound) (hL : PicZeroPrimeTorsionLowerBound)
    (hC : AlgebraicOverRatCardLeContinuum) : PicZeroTorsionCardAlgebraicOverRat := by
  intro k F _ _ _ _ hQ h g hg N hN _
  have : CharZero k := hQ.1
  obtain ⟨_, hT, hfd⟩ := ClTorA_setup h
  have hgen : (g : ℤ) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F :=
    AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.eq_genus_of_isRiemannGenus (riemannRoch_genus_of_isGenus (placesDiscreteOfDegreeOne_of_isFunField V.CBaseT_base h) hg)
  have hgen' : g = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F := by exact_mod_cast hgen
  rw [hgen']
  exact hG _ (B.Pic0Tors k F) _ (fun _ _ => Iff.rfl) (fun n hn x => picZero_divisible_of_charZero h n hn x)
    (fun p hp => ⟨ClTorA_fin0 h p hp.one_lt.le,
      le_antisymm (hU k F h p hp) (hL k F h (hC k hQ) p hp)⟩) N hN

end K
end PadicSections
