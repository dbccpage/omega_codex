import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem rootlessHilbertianUniqueFactorization_of_twoGeneratedIdeals (kl : HilbertianFields.RootlessHilbertianOfTwoGeneratedIdeals) (adv : HilbertianFields.AdicAbsoluteValueExists) : HilbertianFields.RootlessHilbertianUniqueFactorization := by
  intro R _ _ _ h
  rw [Ring.krullDimLE_one_iff_of_noZeroDivisors] at h
  simp only [not_forall] at h
  obtain ⟨I, I0, hI, nm⟩ := h
  obtain ⟨x, xI, hx⟩ := hI.exists_mem_prime_of_ne_bot I0
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal I hI.ne_top
  obtain ⟨y₀, ym, yI⟩ : ∃ y ∈ m, y ∉ I := by
    by_contra q
    refine nm ?_
    have : I = m := le_antisymm le fun y hy => by
      by_contra r
      exact q ⟨y, hy, r⟩
    exact this ▸ hm
  have xy : ¬ x ∣ y₀ := by
    rintro ⟨t, rfl⟩
    exact yI (I.mul_mem_right t xI)
  obtain ⟨v, v1, v2, v3⟩ := adv R x hx fun z hz => by
    by_contra z0
    obtain ⟨n, a, na, rfl⟩ := WfDvdMonoid.max_power_factor z0 hx.irreducible
    have := hz (n + 1)
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n hx.ne_zero)] at this
    exact na this
  refine kl R R (FractionRing R) Unit (RingHom.id R) (fun _ => v) x Function.injective_id hx.ne_zero (fun _ => v1)
    (fun z n => (v2 z n).trans ⟨fun a _ => a, fun a => a ()⟩) fun c c0 => ?_
  obtain ⟨a, c', nc, rfl⟩ := WfDvdMonoid.max_power_factor c0 hx.irreducible
  have ny : ¬ x ∣ y₀ * c' := fun q => (hx.dvd_or_dvd q).elim xy nc
  refine ⟨a + 1, y₀ * c', fun _ => v3 _ ny, fun q => ?_⟩
  obtain ⟨p, r, e⟩ := Ideal.mem_span_pair.1 q
  simp only [RingHom.id_apply] at e
  obtain ⟨r', rfl⟩ : x ^ a ∣ r := hx.pow_dvd_of_dvd_mul_right a ny ⟨c' - p * x, by linear_combination e⟩
  have e' : c' * (1 - r' * y₀) = x * p := mul_left_cancel₀ (pow_ne_zero a hx.ne_zero) (by linear_combination -e)
  obtain ⟨t, ht⟩ := (hx.dvd_or_dvd (⟨p, e'⟩ : x ∣ c' * (1 - r' * y₀))).resolve_left nc
  refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
  have : (1 : R) = x * t + r' * y₀ := by linear_combination ht
  rw [this]
  exact add_mem (m.mul_mem_right t (le xI)) (m.mul_mem_left r' ym)

end HilbertianFields.HilbertianProofs
