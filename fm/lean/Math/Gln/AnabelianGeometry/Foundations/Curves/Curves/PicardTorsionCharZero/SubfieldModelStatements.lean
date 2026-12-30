import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.DescentStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Statement

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

def ExistsSmallAlgClosedSubfield : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (S : Finset k),
  ∃ (k0 : Type) (_ : Field k0) (_ : IsAlgClosed k0) (_ : CharZero k0) (_ : Algebra k0 k),
    Cardinal.mk k0 ≤ Cardinal.continuum ∧ ∀ s ∈ S, s ∈ Set.range (algebraMap k0 k)

def FunctionFieldDescentToSmallField : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
  [Algebra k F], B.IsFunField k F →
    ∃ (_ : Algebra (RatFunc k) F) (_ : FiniteDimensional (RatFunc k) F)
      (_ : IsScalarTower k (RatFunc k) F) (k0 F0 : Type) (_ : Field k0) (_ : IsAlgClosed k0)
      (_ : CharZero k0) (_ : Algebra k0 k) (_ : Field F0) (_ : Algebra (RatFunc k0) F0)
      (_ : FiniteDimensional (RatFunc k0) F0) (_ : Algebra k0 F0)
      (_ : IsScalarTower k0 (RatFunc k0) F0) (ι : F0 →+* F),
      IsConstExt k0 k ι ∧ Cardinal.mk k0 ≤ Cardinal.continuum

def IsFunFieldOfFiniteOverRatFunc : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F], B.IsFunField k F

def PicZeroTorsionConstantExtInjective : Prop := ∀ (k0 k : Type) [Field k0] [IsAlgClosed k0] [CharZero k0] [Field k]
  [IsAlgClosed k] [CharZero k] [Algebra k0 k] (F0 F : Type) [Field F0] [Algebra (RatFunc k0) F0]
  [FiniteDimensional (RatFunc k0) F0] [Algebra k0 F0] [IsScalarTower k0 (RatFunc k0) F0]
  [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] (ι : F0 →+* F), IsConstExt k0 k ι → ∀ N : ℕ,
    ∃ φ : B.Pic0Tors k0 F0 N → B.Pic0Tors k F N, Function.Injective φ

theorem picZeroTorsionCardCharZero_of_descentToSmallField (hG : DivisibleGroupTorsionCard) (hU : PicZeroPrimeTorsionUpperBound) (hL : PicZeroPrimeTorsionLowerBound)
    (hF : IsFunFieldOfFiniteOverRatFunc) (hI : PicZeroTorsionConstantExtInjective) (hD : FunctionFieldDescentToSmallField) : PicZeroTorsionCardCharZero := by
  intro k F _ _ _ _ _ h g hg N hN _
  obtain ⟨_, _, _, k0, F0, _, _, _, _, _, _, _, _, _, ι, hι, hc⟩ := hD k F h
  have h0 : B.IsFunField k0 F0 := hF k0 F0
  have e1 := eq_gen_of_isGenus h hg
  have e0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k0 F0 = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F :=
    ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.functionField_extensionStatement_holds k0 F0) k F ι hι).1.symm
  refine hG _ (B.Pic0Tors k F) (2 * g) (fun _ _ => Iff.rfl) (fun n hn x => picZero_divisible_of_charZero h n hn x)
    (fun p hp => ⟨ClTorA_fin0 h p hp.one_lt.le, le_antisymm ?_ ?_⟩) N hN
  · rw [e1]; exact hU k F h p hp
  · have := ClTorA_fin0 h p hp.one_lt.le
    obtain ⟨φ, hφ⟩ := hI k0 k F0 F ι hι p
    calc p ^ (2 * g) ≤ Nat.card (B.Pic0Tors k0 F0 p) := by
          rw [e1, ← e0]; exact hL k0 F0 h0 hc p hp
      _ ≤ Nat.card (B.Pic0Tors k F p) := Nat.card_le_card_of_injective φ hφ

end K
end PadicSections
