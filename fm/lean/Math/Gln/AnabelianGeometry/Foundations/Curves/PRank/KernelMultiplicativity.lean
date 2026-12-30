import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.TorsionClasses.InvariantRepresentatives
import Gln.AnabelianGeometry.Foundations.Statements.PRank.TorsionClassNumbers
import Gln.AnabelianGeometry.Foundations.Curves.PRank.NormFromPower

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

theorem BKerMult_pos (X : Type) (τ : Equiv.Perm X) (P0 : X) (Pr : AddSubgroup (X →₀ ℤ))
    (Q g : ℕ) (hax : AbstractFrobeniusSetting X τ P0 Pr Q g) (m : ℕ) (hm1 : 1 ≤ m) :
    0 < Nat.card (InvariantDegreeZeroClasses (τ ^ m) Pr) := by
  have hfix : ∀ k : ℕ, 1 ≤ k → {x : X | ((τ ^ m) ^ k) x = x}.Finite := fun k hk => by
    rw [← pow_mul]; exact hax.fin _ (Nat.mul_pos hm1 hk)
  have hQ : 2 ≤ Q ^ m := le_trans hax.two_le (Nat.le_self_pow (by omega) Q)
  have h0 : (τ ^ m) P0 = P0 := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hax.fix0 m
  have : Finite (InvariantDegreeZeroClasses (τ ^ m) Pr) :=
    (classesOnLine_holds₂ X _ P0 Pr _ g hQ h0 hax.degree_principal (mul_ncard_effective_eq_sum newton_eulerProductLogDeriv_holds _ ℂ hfix).1 (hax.cnt m hm1)).1
  exact Nat.card_pos

theorem classNumberNormPowMultiple_holds : ClassNumberNormPowMultiple := by
  intro X τ P0 Pr Q g hax p hp h1 h2
  obtain ⟨m0, hm01, -, hrep0⟩ := PadicSections.Z.classesInvariantUnderSomePower_holds X τ P0 Pr Q g hax _ h2 1 le_rfl
  refine ⟨m0, hm01, fun m hm hdvd => ⟨BKerMult_pos X τ P0 Pr Q g hax m hm, ?_⟩⟩
  refine BKerMultCore_main X τ P0 Pr Q g hax p hp m hm fun x hx => ?_
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨E, hE, hEx⟩ := hrep0 x hx
  exact ⟨E, by rw [pow_mul]; exact invariant_perm_pow hE k, hEx⟩

end G
end PadicSections
