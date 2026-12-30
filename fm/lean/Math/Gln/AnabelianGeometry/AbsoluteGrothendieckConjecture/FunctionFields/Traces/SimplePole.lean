import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k]

theorem ratFunc_num_div_mul_eq_mul_denom {P Q : k[X]} (hQ : Q ≠ 0) :
    (algebraMap k[X] (RatFunc k) P / algebraMap _ _ Q).num * Q =
      P * (algebraMap k[X] (RatFunc k) P / algebraMap _ _ Q).denom := by
  set f := algebraMap k[X] (RatFunc k) P / algebraMap _ _ Q with hf
  have e := RatFunc.num_div_denom f
  have h1 : algebraMap k[X] (RatFunc k) f.denom ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact RatFunc.denom_ne_zero f
  have h2 : algebraMap k[X] (RatFunc k) Q ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hQ
  conv_rhs at e => rw [hf]
  rw [div_eq_div_iff h1 h2] at e
  apply IsFractionRing.injective k[X] (RatFunc k)
  rw [map_mul, map_mul, e]

theorem div_mem_cutFin_of_not_dvd {p : k[X]} (hp : Prime p) {S C : k[X]} (hC : ¬ p ∣ C) :
    algebraMap k[X] (RatFunc k) S / algebraMap _ _ C ∈ cutFin p hp := by
  rw [cutFin_mem_iff]
  intro h
  exact hC (h.trans (RatFunc.denom_div_dvd _ _))

theorem X_sub_C_eq_algebraMap_polynomial (α : k) : RatFunc.X - RatFunc.C α = algebraMap k[X] (RatFunc k) (X - C α) := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem mem_cutFin_of_simple_pole_res_eq_zero (α : k) {g : RatFunc k}
    (hg : (RatFunc.X - RatFunc.C α) * g ∈ cutFin (X - C α) (irreducible_X_sub_C α).prime)
    (hr : res (X - C α) g = 0) : g ∈ cutFin (X - C α) (irreducible_X_sub_C α).prime := by
  have hp : (X - C α).Monic := monic_X_sub_C α
  have hirr : Irreducible (X - C α) := irreducible_X_sub_C α
  have hpr : Prime (X - C α) := hirr.prime
  obtain ⟨S, hS⟩ := eq_principal_add_thm hp hirr g
  have hC : ¬ (X - C α) ∣ poleCofactor (X - C α) g := principal_not_dvd_cofactor hp hirr g
  have hRdeg := (principalNum_spec_thm hp hirr g).1
  have hRdvd := (principalNum_spec_thm hp hirr g).2
  rcases Nat.eq_zero_or_pos (poleOrd (X - C α) g) with hm | hm
  · rw [hS, hm, pow_zero, map_one, div_one]
    exact add_mem (cutFin_algebraMap hpr _) (div_mem_cutFin_of_not_dvd hpr hC)
  exfalso
  have hpR : ¬ (X - C α) ∣ principalNum (X - C α) g := by
    intro hd
    have h1 : (X - C α) ∣ g.num := by
      have h4 : (X - C α) ∣ g.num - principalNum (X - C α) g * poleCofactor (X - C α) g :=
        (dvd_pow_self _ hm.ne').trans hRdvd
      have h2 : (X - C α) ∣ principalNum (X - C α) g * poleCofactor (X - C α) g := dvd_mul_of_dvd_left hd _
      simpa using dvd_add h4 h2
    have h3 : (X - C α) ∣ g.denom := (dvd_pow_self _ hm.ne').trans (principal_pow_dvd_denom hp hirr g)
    exact hpr.not_unit ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' h1 h3)
  have hR0 : principalNum (X - C α) g ≠ 0 := fun h0 => hpR (h0 ▸ dvd_zero _)
  rcases Nat.lt_or_ge (poleOrd (X - C α) g) 2 with hm2 | hm2
  · have hm1 : poleOrd (X - C α) g = 1 := by omega
    have hres : res (X - C α) g = (principalNum (X - C α) g).coeff 0 := by
      show (principalNum (X - C α) g).coeff (((X - C α) ^ poleOrd (X - C α) g).natDegree - 1) = _
      rw [hm1, pow_one, natDegree_X_sub_C]
    have hnd : (principalNum (X - C α) g).natDegree = 0 := by
      have := natDegree_lt_natDegree hR0 hRdeg
      rw [hm1, pow_one, natDegree_X_sub_C] at this
      omega
    apply hR0
    rw [eq_C_of_natDegree_eq_zero hnd, ← hres, hr, map_zero]
  · obtain ⟨n, hn⟩ : ∃ n, poleOrd (X - C α) g = n + 2 := ⟨poleOrd (X - C α) g - 2, by omega⟩
    set R := principalNum (X - C α) g
    set Cf := poleCofactor (X - C α) g
    have hp0 : algebraMap k[X] (RatFunc k) (X - C α) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact X_sub_C_ne_zero α
    have hC0 : algebraMap k[X] (RatFunc k) Cf ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact principal_cofactor_ne_zero hp hirr g
    set A := algebraMap k[X] (RatFunc k) R / algebraMap _ _ ((X - C α) ^ (n + 1)) with hA
    have e : (RatFunc.X - RatFunc.C α) * g = A + algebraMap k[X] (RatFunc k) ((X - C α) * S) / algebraMap _ _ Cf := by
      rw [hS, hn, hA, X_sub_C_eq_algebraMap_polynomial]
      simp only [map_pow, map_mul]
      field_simp
      ring
    have hAm : A ∈ cutFin (X - C α) hpr := by
      have : A = (RatFunc.X - RatFunc.C α) * g -
          algebraMap k[X] (RatFunc k) ((X - C α) * S) / algebraMap _ _ Cf := by rw [e]; ring
      rw [this]
      exact sub_mem hg (div_mem_cutFin_of_not_dvd hpr hC)
    rw [cutFin_mem_iff] at hAm
    have hx := ratFunc_num_div_mul_eq_mul_denom (P := R) (pow_ne_zero (n + 1) (X_sub_C_ne_zero α))
    rw [← hA] at hx
    have h5 : (X - C α) ∣ R * A.denom := by
      rw [← hx]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rcases hpr.dvd_or_dvd h5 with h6 | h6
    · exact hpR h6
    · exact hAm h6

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
