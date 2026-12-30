import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.TorsionClassNumbers

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

private theorem bGlueP_exp {p a b c c' : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c) (hc' : ¬ p ∣ c')
    (h : p ^ a * c = p ^ b * c') : a = b := by
  have := Fact.mk hp
  have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ dvd_zero p)
  have hc0' : c' ≠ 0 := fun h0 => hc' (h0 ▸ dvd_zero p)
  have := congrArg (padicValNat p) h
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hc0, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hc0',
    padicValNat.prime_pow, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hc,
    padicValNat.eq_zero_of_not_dvd hc'] at this
  omega

theorem bPTors_of (hK : ClassNumberNormPowMultiple) (hT : PTorsionCardPrimePow) : PTorsionEqOfClassNumbersEq := by
  intro X X' τ τ' P0 P0' Pr Pr' Q g h h' p hp f1 f2 f1' f2' hc
  obtain ⟨m0, hm0, H⟩ := hK X τ P0 Pr Q g h p hp f1 f2
  obtain ⟨m1, hm1, H'⟩ := hK X' τ' P0' Pr' Q g h' p hp f1' f2'
  have hm : 1 ≤ m0 * m1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmp : 1 ≤ m0 * m1 * p := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) hp.ne_zero)
  obtain ⟨-, c, hc1, e1⟩ := H (m0 * m1) hm (dvd_mul_right _ _)
  obtain ⟨hpos', c', hc1', e1'⟩ := H' (m0 * m1) hm (dvd_mul_left _ _)
  rw [hc _ hmp, hc _ hm] at e1
  obtain ⟨a, ha⟩ := hT (AbstractPicZero X Pr) p hp f1
  obtain ⟨b, hb⟩ := hT (AbstractPicZero X' Pr') p hp f1'
  have e := e1.symm.trans e1'
  rw [ha, hb, mul_assoc, mul_assoc] at e
  have e2 := Nat.eq_of_mul_eq_mul_left hpos' e
  rw [ha, hb, bGlueP_exp hp hc1 hc1' e2]

end G
end PadicSections
