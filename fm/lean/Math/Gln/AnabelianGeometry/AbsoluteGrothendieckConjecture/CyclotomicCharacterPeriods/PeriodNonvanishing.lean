import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.Defs

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂ WittVector
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_tilt_pth_root_epsilon : ∃ e : TiltIntegers p, e ^ p = rootOfUnityTiltPow (1 : ℤ_[p]) ∧ untiltHom p e = compatRootOfUnity p 1 :=
  ⟨_, (flat_shift_pow (compatRootOfUnity p) norm_compatRootOfUnity_zero_le_one compatRootOfUnity_succ).trans rootOfUnityTiltPow_one_eq.symm,
    s0_flat _ _ _⟩

theorem norm_untilt_sub_one_pow_eq_inv_prime (e : TiltIntegers p) (he : e ^ p = rootOfUnityTiltPow (1 : ℤ_[p])) :
    ‖untiltHom p (e - 1)‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  have hpp := hp.out
  have hp1r : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hv := norm_untiltHom_rootOfUnityTiltPow_sub_one (p := p)
  rw [← he, ← one_pow p, ← sub_pow_char, map_pow, norm_pow] at hv
  rw [← pow_left_inj₀ (by positivity) (by positivity) hpp.ne_zero, ← pow_mul, mul_comm, pow_mul, hv,
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity), Nat.cast_sub hpp.one_le,
    Nat.cast_one]
  rw [show -((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) - 1) = -(p : ℝ) by
    field_simp [(sub_pos.mpr hp1r).ne']]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

theorem thetaTiltLogEpsilon_ne_zero : thetaTiltLogEpsilon p ≠ 0 := by
  have hpp := hp.out
  obtain ⟨e, he, hs⟩ := exists_tilt_pth_root_epsilon (p := p)
  have hprim : IsPrimitiveRoot (compatRootOfUnity p 1) p := by
    have := compatRootOfUnity_one (p := p); rwa [pow_one] at this
  set ω : WittVector p (TiltIntegers p) := ∑ i ∈ Finset.range p, teichmuller p e ^ i with hω
  have hθω : fontaineTheta (unitBallSubring ℂ_[p]) p ω = 0 := by
    apply Subtype.ext
    have h : ((fontaineTheta (unitBallSubring ℂ_[p]) p ω : unitBallSubring ℂ_[p]) : ℂ_[p]) =
        ∑ i ∈ Finset.range p, compatRootOfUnity p 1 ^ i := by
      simp only [hω, map_sum, map_pow, fontaineTheta_teichmuller, AddSubmonoidClass.coe_finsetSum,
        SubmonoidClass.coe_pow]
      rw [← untiltHom_apply, hs]
    rw [h, hprim.geom_sum_eq_zero hpp.one_lt]; rfl
  have hk : ω ∈ RingHom.ker (fontaineTheta (unitBallSubring ℂ_[p]) p) := hθω
  rw [kerThetaEqSpanXi_holds, Ideal.mem_span_singleton'] at hk
  obtain ⟨s, hsω⟩ := hk
  have hq : teichmullerSubOneQuotient (rootOfUnityTiltPow (1 : ℤ_[p])) = (teichmuller p e - 1) * s := by
    apply teichmullerSubOneQuotient_unique (rootOfUnityTiltPow_untilt 1)
    rw [← he, map_pow, ← geom_sum_mul, ← hω, ← hsω]
    ring
  have h0 : pFlatElement p * s.coeff 0 * (e - 1) = (e - 1) ^ p := by
    have := congrArg (fun w : WittVector p (TiltIntegers p) => WittVector.constantCoeff w) hsω
    simp only [hω, map_mul, map_sum, map_pow, constantCoeff_apply, teichmuller_coeff_zero] at this
    rw [thetaKernelGenerator_coeff] at this
    rw [sub_pow_char, one_pow, ← geom_sum_mul, ← this]
    ring
  have hn := norm_untilt_sub_one_pow_eq_inv_prime e he
  have he1 : e - 1 ≠ 0 := by
    intro h
    have : untiltHom p e = 1 := by rw [sub_eq_zero.1 h, map_one]
    exact hprim.ne_one hpp.one_lt (hs ▸ this)
  have hx : 0 < ‖untiltHom p (e - 1)‖ := norm_pos_iff.2 (untiltHom_ne_zero he1)
  have hs0 : ‖untiltHom p (s.coeff 0)‖ = 1 := by
    have e2 := congrArg (fun x => ‖untiltHom p x‖) h0
    simp only [map_mul, map_pow, norm_mul, norm_pow, untiltHom_pFlatElement, padicComplex_norm_prime₄] at e2
    have hxp : ‖untiltHom p (e - 1)‖ ^ p = (p : ℝ)⁻¹ * ‖untiltHom p (e - 1)‖ := by
      rw [← hn, ← pow_succ, Nat.sub_add_cancel hpp.one_le]
    rw [hxp] at e2
    have hp0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hpp.ne_zero)
    have e3 := mul_right_cancel₀ hx.ne' e2
    exact mul_left_cancel₀ hp0 (e3.trans (mul_one _).symm)
  have hmod : ‖((fontaineTheta (unitBallSubring ℂ_[p]) p s : unitBallSubring ℂ_[p]) : ℂ_[p]) -
      untiltHom p (s.coeff 0)‖ ≤ ‖(p : ℂ_[p])‖ := by
    have hz : Ideal.Quotient.mk (Ideal.span {(p : unitBallSubring ℂ_[p])})
        (fontaineTheta (unitBallSubring ℂ_[p]) p s - (s.coeff 0).untilt) = 0 := by
      rw [map_sub, mk_fontaineTheta, PreTilt.mk_untilt_eq_coeff_zero, sub_self]
    rw [unitBallSubring_mk_eq_zero_iff_norm_le] at hz
    simpa [untiltHom_apply] using hz
  have hθs : ((fontaineTheta (unitBallSubring ℂ_[p]) p s : unitBallSubring ℂ_[p]) : ℂ_[p]) ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, hs0] at hmod
    exact absurd (padicComplex_norm_prime_lt_one₄ p) (not_lt.2 hmod)
  have hL : thetaTiltLogEpsilon p = (compatRootOfUnity p 1 - 1) *
      ((fontaineTheta (unitBallSubring ℂ_[p]) p s : unitBallSubring ℂ_[p]) : ℂ_[p]) := by
    rw [thetaTiltLogEpsilon, thetaTiltLog, hq, map_mul, map_sub, fontaineTheta_teichmuller, map_one,
      Subring.coe_mul, AddSubgroupClass.coe_sub, Subring.coe_one, ← untiltHom_apply, hs]
  rw [hL]
  exact mul_ne_zero (sub_ne_zero.2 (hprim.ne_one hpp.one_lt)) hθs

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
