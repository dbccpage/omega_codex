import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part11

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Filter
theorem auxiliary_assertion_of : TwistInjectiveOnLines := by
  intro p _ κ α β n p2 hc hm ⟨x0, x00, hx0⟩ hn
  obtain ⟨k, hk⟩ : ∃ k : ℤ_[p] → ℤ_[p], k = fun z : ℤ_[p] => κ z := ⟨_, rfl⟩
  have kk : ∀ z : ℤ_[p], k z = κ z := fun z => by rw [hk]
  have H : isAdditiveSmallNearOne k := hk ▸ isAdditiveSmallNearOne_of_continuousAt hc hm
  have nf : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → n x y = knF k α β x y := fun x y a b c => by rw [hn, hk]; exact weighted_character_sum_normal_form hm α β a b c
  have p0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  rcases zero_near_one_or_injective H with Z | J
  · have hπ : k p ≠ 0 := fun h => by
      have all0 : ∀ z : ℤ_[p], z ≠ 0 → k z = 0 := fun z hz => by
        obtain ⟨i, u, rfl⟩ := padicInt_exists_unit_mul_pow hz
        rw [mul_comm, apply_pow_mul_unit_eq_mul H Z u.isUnit, h, mul_zero]
      rcases le_total ‖x0‖ 1 with l | l
      · exact hx0 ((kk ⟨x0, l⟩).symm.trans (all0 _ fun o => x00 (congrArg Subtype.val o)))
      · have l' : ‖x0⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ l
        have a : κ x0⁻¹ = 0 := (kk ⟨x0⁻¹, l'⟩).symm.trans (all0 _ fun o => inv_ne_zero x00 (congrArg Subtype.val o))
        have b := hm x0 x00 x0⁻¹ (inv_ne_zero x00)
        have c : κ 1 = 0 := (kk 1).symm.trans (additive_character_map_one H)
        rw [mul_inv_cancel₀ x00, c, a, add_zero] at b
        exact hx0 b.symm
    have ev : ∀ᶠ v : ℕ in atTop, β ≠ v * k p := by
      have fi : {v : ℕ | β = v * k p}.Finite := Set.Subsingleton.finite fun v hv v' hv' => by
        have q : ((v : ℤ_[p]) - v') * k p = 0 := by rw [sub_mul, ← (show β = v * k p from hv), ← (show β = v' * k p from hv'), sub_self]
        exact Nat.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_right hπ))
      have := fi.eventually_cofinite_notMem
      rwa [Nat.cofinite_eq_atTop] at this
    filter_upwards [eventually_ge_atTop 1, ev] with v v1 hv a b c pa em vc
    refine eventually_injective_second_variable H nf v1 pa em vc (Set.finite_empty.subset fun t ht => hv ?_)
    obtain ⟨uB, m1, um, e⟩ := isUnit_and_sum_eq_pow_mul_unit v1 pa em vc t
    have ht' : k ((b : ℤ_[p]) + (p : ℤ_[p]) ^ c * t) - k ((a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t)) + β = 0 := ht
    rw [e, apply_pow_mul_unit_eq_mul H Z um, apply_unit_eq_zero_of_zero_near_one H Z uB] at ht'
    linear_combination ht'
  · filter_upwards [eventually_ge_atTop 1] with v v1 a b c pa em vc
    refine eventually_injective_second_variable H nf v1 pa em vc (Set.Subsingleton.finite fun t ht t' ht' => ?_)
    replace ht : k ((b : ℤ_[p]) + (p : ℤ_[p]) ^ c * t) - k ((a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t)) + β = 0 := ht
    replace ht' : k ((b : ℤ_[p]) + (p : ℤ_[p]) ^ c * t') - k ((a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t')) + β = 0 := ht'
    obtain ⟨uB, m1, ⟨μ, rfl⟩, e⟩ := isUnit_and_sum_eq_pow_mul_unit v1 pa em vc t
    obtain ⟨uB', m1', um', e'⟩ := isUnit_and_sum_eq_pow_mul_unit v1 pa em vc t'
    have z1 : (a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t) ≠ 0 := e ▸ mul_ne_zero (pow_ne_zero _ p0) μ.ne_zero
    have z2 : (a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t') ≠ 0 := e' ▸ mul_ne_zero (pow_ne_zero _ p0) um'.ne_zero
    obtain ⟨c1, rfl⟩ : ∃ c1, c = v + 1 + c1 := ⟨c - v - 1, by omega⟩
    obtain ⟨ub, hb⟩ := uB'
    have s1 : ((b : ℤ_[p]) + (p : ℤ_[p]) ^ (v + 1 + c1) * t') * ((a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ (v + 1 + c1) * t)) * ((p : ℤ_[p]) * (a * (p : ℤ_[p]) ^ c1 * (t - t') * (ub⁻¹ : ℤ_[p]ˣ) * (μ⁻¹ : ℤ_[p]ˣ))) =
        a * (p : ℤ_[p]) ^ (v + 1 + c1) * (t - t') := by
      rw [e, ← hb]
      linear_combination ((a : ℤ_[p]) * (p : ℤ_[p]) ^ (v + 1 + c1) * (t - t') * (μ * (μ⁻¹ : ℤ_[p]ˣ))) * ub.mul_inv + ((a : ℤ_[p]) * (p : ℤ_[p]) ^ (v + 1 + c1) * (t - t')) * μ.mul_inv
    have hN := int_eq_of_character_eq_of_principal_unit H J p2 (N1 := (b + (p : ℤ) ^ (v + 1 + c1) * t) * (a + (b + (p : ℤ) ^ (v + 1 + c1) * t'))) (N2 := (b + (p : ℤ) ^ (v + 1 + c1) * t') * (a + (b + (p : ℤ) ^ (v + 1 + c1) * t)))
      (ξ := (p : ℤ_[p]) * (a * (p : ℤ_[p]) ^ c1 * (t - t') * (ub⁻¹ : ℤ_[p]ˣ) * (μ⁻¹ : ℤ_[p]ˣ))) ((Int.cast_ne_zero (α := ℤ_[p])).1 (by push_cast; exact mul_ne_zero (hb ▸ ub.ne_zero) z1)) (Dvd.intro _ rfl)
      (by push_cast; linear_combination -s1) (by
        push_cast
        rw [H.1 _ uB.ne_zero _ z2, H.1 _ (hb ▸ ub.ne_zero) _ z1]
        linear_combination ht - ht')
    have q : a * (p : ℤ) ^ (v + 1 + c1) * (t - t') = 0 := by linear_combination hN
    have a0 : a ≠ 0 := fun o => pa (o ▸ dvd_zero _)
    exact sub_eq_zero.1 ((mul_eq_zero.1 q).resolve_left (mul_ne_zero a0 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))))
end ProPGrothendieck.MotivicMarkedExtensions.G
