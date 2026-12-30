import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.EpsilonStability
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open WeilDeligneTheory

theorem v_unit_of_sq {x : Pt} {u : x.K} {m : ℕ} (hm : 1 ≤ m)
    (h : Valued.v (u - 1) ^ 2 ≤ WithZero.exp (-(m : ℤ))) : Valued.v u = 1 := by
  have h1 : Valued.v (u - 1) < 1 := by
    by_contra hc
    push Not at hc
    have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ Valued.v (u - 1) ^ 2 := one_le_pow₀ hc
    have h3 : WithZero.exp (-(m : ℤ)) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by omega)
    exact absurd (h2.trans h) (not_le.2 h3)
  have e : u = (u - 1) + 1 := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h1), map_one]

theorem gamma_element_mul_unramified {x : Pt} {ψ : AddChar x.K Circle} {α : x.Kˣ →* ℂˣ} {γ : x.Kˣ} (hc : 1 ≤ cond x α)
    (h : LocalCoefficients.Stab.IsAdditiveLinearisation ψ α γ) (z : ℂ) : LocalCoefficients.Stab.IsAdditiveLinearisation ψ (α * E.om x z) γ := by
  intro u hu
  rw [E.conductor_mul_normQuasicharacter] at hu
  rw [MonoidHom.mul_apply, Units.val_mul, E.normQuasicharacter_eq_one_of_valued_eq_one z (v_unit_of_sq hc hu), Units.val_one, mul_one]
  exact h u hu

theorem conductor_unramified_eq_zero (x : Pt) (z : ℂ) : cond x (E.om x z) = 0 := by
  have e := E.conductor_mul_normQuasicharacter (1 : x.Kˣ →* ℂˣ) z
  rw [show (1 : x.Kˣ →* ℂˣ) * E.om x z = E.om x z from MonoidHom.ext fun a => one_mul _] at e
  rw [e]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by intro u _ _; rfl))

theorem rep_stab {x : Pt} {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) {d : ℕ} {σ : x.W →* Mat d ℂ}
    (h : Smooth σ) : ∃ N : ℕ, 2 ≤ N ∧ ∀ α : x.Kˣ →* ℂˣ, Continuous α → N ≤ cond x α →
      (∀ z s, SymmetricPowerDeduction.Loc.ParameterLFactorInv (parameterOfCharacter x (ch σ * chQ x (α * E.om x z))) s = 1) ∧
      ∀ w : x.W, LocalCoefficients.Stab.IsAdditiveLinearisation ψ α (weilReciprocityMap x w) → ∀ z : ℂ,
        deligneEpsilon x ψ (sd x ψ) (ch σ * chQ x (α * E.om x z)) =
          (Matrix.det (σ w) * (E.om x z (weilReciprocityMap x w) : ℂ) ^ d) * tate x α ψ (sd x ψ) ^ d := by
  obtain ⟨N, h1, h2, h3⟩ := ((LocalCoefficients.Stab.deligne_epsilon_twist_eq_det_mul_tate_pow g h).and ((LocalCoefficients.Stab.L_stab h).and (Filter.eventually_ge_atTop 2))).exists
  refine ⟨N, h3, fun α c hN => ⟨fun z s => ?_, fun w hw z => ?_⟩⟩
  · exact h2 (α * E.om x z) (c.mul (E.continuous_normQuasicharacter z)) (by rw [E.conductor_mul_normQuasicharacter]; exact hN) s
  · have hc2 : 2 ≤ cond x α := h3.trans hN
    have hd := (psi'.sd x ψ g).1
    rw [h1 (α * E.om x z) (c.mul (E.continuous_normQuasicharacter z)) (by rw [E.conductor_mul_normQuasicharacter]; exact hN) w (gamma_element_mul_unramified (by omega) hw z) _ hd]
    have st := (ClassFieldsTheory.stab x ψ (sd x ψ) α g hd c hc2).2 (weilReciprocityMap x w) hw
    have t := (st.2 (E.om x z) (E.continuous_normQuasicharacter z) (by rw [conductor_unramified_eq_zero]; omega)).2
    rw [mul_comm (E.om x z) α] at t
    rw [t, mul_pow, mul_assoc]

end ArtinGaloisProofs.e_st
