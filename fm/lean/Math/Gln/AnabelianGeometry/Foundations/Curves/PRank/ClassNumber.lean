import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.ClassNumberTransfer
import Gln.AnabelianGeometry.Foundations.Curves.PRank.EffectiveDivisorCount

namespace PadicSections
namespace G
open PadicSections.K AbsoluteGrothendieck.ClassGroupPTorsion

theorem finite_eff_of_finite_periodicPts {X : Type} (τ : Equiv.Perm X)
    (hf : ∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite) (n : ℕ) : (Eff τ n).Finite :=
  (newton_eulerProductLogDeriv_holds X τ ℚ (fun _ => 1) hf (fun _ _ _ _ => by simp) n).1

theorem ncard_eff_mul_eq_classNumber_mul {X : Type} {τ : Equiv.Perm X} {P0 : X} {Pr : AddSubgroup (X →₀ ℤ)} {Q g : ℕ}
    (ax : AbstractFrobeniusSetting X τ P0 Pr Q g) (r : ℕ) (hr : 1 ≤ r) :
    ((Eff (τ ^ r) (2 * g)).ncard : ℤ) * (((Q ^ r : ℕ) : ℤ) - 1) =
      Nat.card (InvariantDegreeZeroClasses (τ ^ r) Pr) * (((Q ^ r : ℕ) : ℤ) ^ (2 * g + 1 - g) - 1) := by
  have hQ : 2 ≤ Q ^ r := le_trans ax.two_le (Nat.le_self_pow (by omega) Q)
  have hfix : (τ ^ r) P0 = P0 := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self ax.fix0 r
  have hfin : ∀ m : ℕ, 1 ≤ m → {x : X | ((τ ^ r) ^ m) x = x}.Finite := by
    intro m hm
    rw [← pow_mul]
    exact ax.fin (r * m) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h := (classesOnLine_holds₂ X (τ ^ r) P0 Pr (Q ^ r) g hQ hfix ax.degree_principal (finite_eff_of_finite_periodicPts _ hfin)
    (ax.cnt r hr)).2 (2 * g) (by omega)
  exact h.1

theorem classNumbersEqOfBijection_holds : ClassNumbersEqOfBijection := by
  intro X X' τ τ' P0 P0' Pr Pr' Q g ax ax' e he r hr
  have h1 := ncard_eff_mul_eq_classNumber_mul ax r hr
  have h2 := ncard_eff_mul_eq_classNumber_mul ax' r hr
  rw [ncard_eff_eq_of_semiconj (τ ^ r) (τ' ^ r) e (perm_pow_semiconj_of_semiconj τ τ' e he r)] at h2
  rw [h1] at h2
  have hQ : 2 ≤ Q ^ r := le_trans ax.two_le (Nat.le_self_pow (by omega) Q)
  have hpos : (((Q ^ r : ℕ) : ℤ) ^ (2 * g + 1 - g) - 1) ≠ 0 := by
    have : (1 : ℤ) < ((Q ^ r : ℕ) : ℤ) ^ (2 * g + 1 - g) :=
      one_lt_pow₀ (by exact_mod_cast hQ) (by omega)
    omega
  exact_mod_cast mul_right_cancel₀ hpos h2

end G
end PadicSections
