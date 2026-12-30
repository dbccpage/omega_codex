import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FontaineTheta.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.MultivariableSenOperator.Inst WittVector

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂

variable {p : ℕ} [hp : Fact p.Prime]

theorem flat_shift_pow (r : ℕ → ℂ_[p]) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) :
    preTiltOfRootSystem (fun k => r (k + 1)) (roots_norm h0 hr 1) (fun k => hr (k + 1)) ^ p =
      preTiltOfRootSystem r h0 hr := by
  apply Perfection.ext; intro k
  show PreTilt.coeff k (preTiltOfRootSystem (fun k => r (k + 1)) (roots_norm h0 hr 1)
    (fun k => hr (k + 1)) ^ p) = PreTilt.coeff k (preTiltOfRootSystem r h0 hr)
  rw [map_pow, preTiltOfRootSystem_coeff, preTiltOfRootSystem_coeff, ← map_pow]
  congr 1; apply Subtype.ext
  simp only [SubmonoidClass.coe_pow]
  exact hr k

theorem s0_flat (r : ℕ → ℂ_[p]) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) :
    untiltHom p (preTiltOfRootSystem r h0 hr) = r 0 := by
  rw [untiltHom_apply, preTiltOfRootSystem_untilt]

theorem norm_compatRootOfUnity_zero_le_one : ‖compatRootOfUnity p 0‖ ≤ 1 := by
  rw [show compatRootOfUnity p 0 = 1 from rfl, norm_one]

theorem rootOfUnityTiltPow_one_eq : rootOfUnityTiltPow (1 : ℤ_[p]) = preTiltOfRootSystem (compatRootOfUnity p) norm_compatRootOfUnity_zero_le_one compatRootOfUnity_succ := by
  apply preTiltOfRootSystem_congr
  intro n
  rcases n with _ | n
  · show compatRootOfUnity p 0 ^ _ = compatRootOfUnity p 0
    rw [show compatRootOfUnity p 0 = 1 from rfl, one_pow]
  · have h1 : (1 : ℤ_[p]).appr (n + 1) = 1 := by
      have h := toZModPow_appr (1 : ℤ_[p]) (n + 1)
      rw [map_one] at h
      have h2 := congrArg ZMod.val h
      have hlt : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) hp.out.one_lt
      have : Fact (1 < p ^ (n + 1)) := ⟨hlt⟩
      rw [ZMod.val_one, ZMod.val_cast_of_lt (PadicInt.appr_lt _ _)] at h2
      exact h2.symm
    show compatRootOfUnity p (n + 1) ^ (1 : ℤ_[p]).appr (n + 1) = compatRootOfUnity p (n + 1)
    rw [h1, pow_one]

theorem norm_untiltHom_rootOfUnityTiltPow_sub_one : ‖untiltHom p (rootOfUnityTiltPow (1 : ℤ_[p]) - 1)‖ =
    (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
  have hpp := hp.out
  have hq0 : 0 < ‖(p : ℂ_[p])‖ := padicComplex_norm_prime_pos p
  have hq1 : ‖(p : ℂ_[p])‖ < 1 := padicComplex_norm_prime_lt_one₄ p
  have hprim : IsPrimitiveRoot (compatRootOfUnity p 1) p := by
    have := compatRootOfUnity_one (p := p); rwa [pow_one] at this
  have hz2 : compatRootOfUnity p 2 ^ p = compatRootOfUnity p 1 := compatRootOfUnity_succ 1
  have h1 : (‖compatRootOfUnity p 2 - 1‖ ^ p) ^ (p - 1) = ‖(p : ℂ_[p])‖ := by
    rw [norm_zeta2 hprim hz2 hq0 hq1, norm_zeta1 hprim]
  have ha2q : ‖(p : ℂ_[p])‖ < ‖compatRootOfUnity p 2 - 1‖ := by
    by_contra hc
    push Not at hc
    have hlt : ‖compatRootOfUnity p 2 - 1‖ ^ p < ‖(p : ℂ_[p])‖ :=
      lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hc p)
        (pow_lt_self_of_lt_one₀ hq0 hq1 hpp.one_lt)
    have hle : (‖compatRootOfUnity p 2 - 1‖ ^ p) ^ (p - 1) ≤ ‖compatRootOfUnity p 2 - 1‖ ^ p :=
      pow_le_of_le_one (by positivity) (hlt.le.trans hq1.le) (by have := hpp.two_le; omega)
    linarith
  have h1' : ‖(fun k => compatRootOfUnity p (k + 1)) 0‖ ≤ 1 :=
    roots_norm norm_compatRootOfUnity_zero_le_one compatRootOfUnity_succ 1
  have hr1 : ∀ n, (fun k => compatRootOfUnity p (k + 1)) (n + 1) ^ p = (fun k => compatRootOfUnity p (k + 1)) n :=
    fun k => compatRootOfUnity_succ (k + 1)
  obtain ⟨e2, e21, hs2⟩ : ∃ e2 : TiltIntegers p,
      e2 ^ p = preTiltOfRootSystem (fun k => compatRootOfUnity p (k + 1)) h1' hr1 ∧ untiltHom p e2 = compatRootOfUnity p 2 :=
    ⟨_, flat_shift_pow (fun k => compatRootOfUnity p (k + 1)) h1' hr1, s0_flat _ _ _⟩
  have e10 := flat_shift_pow (compatRootOfUnity p) norm_compatRootOfUnity_zero_le_one compatRootOfUnity_succ
  have hd := untiltHom_add_sub (e2 - 1) 1
  rw [sub_add_cancel, map_one, hs2] at hd
  have hs : ‖untiltHom p (e2 - 1)‖ = ‖compatRootOfUnity p 2 - 1‖ := by
    have e : untiltHom p (e2 - 1) = (compatRootOfUnity p 2 - 1) +
        -(compatRootOfUnity p 2 - untiltHom p (e2 - 1) - 1) := by ring
    have hdl : ‖-(compatRootOfUnity p 2 - untiltHom p (e2 - 1) - 1)‖ < ‖compatRootOfUnity p 2 - 1‖ := by
      rw [norm_neg]; exact lt_of_le_of_lt hd ha2q
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hdl.ne', max_eq_left hdl.le]
  have he : rootOfUnityTiltPow (1 : ℤ_[p]) - 1 = ((e2 - 1) ^ p) ^ p := by
    rw [sub_pow_char, one_pow, sub_pow_char, one_pow, e21, e10, rootOfUnityTiltPow_one_eq]
  rw [he, map_pow, map_pow, norm_pow, norm_pow, hs]
  have hp1r : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  rw [← pow_left_inj₀ (by positivity) (by positivity)
    (show p - 1 ≠ 0 by have := hpp.two_le; omega)]
  rw [← pow_mul, mul_comm p (p - 1), pow_mul, h1, padicComplex_norm_prime₄, ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul (by positivity), Nat.cast_sub hpp.one_le, Nat.cast_one]
  rw [show -((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) - 1) = -(p : ℝ) by
    field_simp [(sub_pos.mpr hp1r).ne']]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

theorem untiltHom_pFlatElement : untiltHom p (pFlatElement p) = (p : ℂ_[p]) := s0_flat _ _ _

variable (p) in
theorem normL_of (hp3 : 3 ≤ p)
    (hq : teichmuller p (rootOfUnityTiltPow (1 : ℤ_[p])) - 1 = thetaKernelGenerator p * teichmullerSubOneQuotient (rootOfUnityTiltPow (1 : ℤ_[p]))) :
    normThetaTiltLogEpsilon p := by
  have hpp := hp.out
  have hp1r : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0r : (0 : ℝ) < p := by linarith
  set q := teichmullerSubOneQuotient (rootOfUnityTiltPow (1 : ℤ_[p])) with hqdef
  have h0 : rootOfUnityTiltPow (1 : ℤ_[p]) - 1 = pFlatElement p * q.coeff 0 := by
    have := congrArg (fun w : WittVector p (TiltIntegers p) => WittVector.constantCoeff w) hq
    simp only [map_sub, map_mul, map_one, constantCoeff_apply, teichmuller_coeff_zero,
      thetaKernelGenerator, coeff_p_zero, sub_zero] at this
    exact this
  have hnu : ‖untiltHom p (q.coeff 0)‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    have e := congrArg (fun x => ‖untiltHom p x‖) h0
    simp only [map_mul, norm_mul, untiltHom_pFlatElement, padicComplex_norm_prime₄] at e
    rw [norm_untiltHom_rootOfUnityTiltPow_sub_one] at e
    have hsplit : (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) =
        (p : ℝ)⁻¹ * (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hp0r]
      congr 1
      field_simp [(sub_pos.mpr hp1r).ne']
      ring
    rw [hsplit] at e
    exact (mul_left_cancel₀ (inv_ne_zero hp0r.ne') e).symm
  have hmod : ‖((fontaineTheta (unitBallSubring ℂ_[p]) p q : unitBallSubring ℂ_[p]) : ℂ_[p]) -
      untiltHom p (q.coeff 0)‖ ≤ ‖(p : ℂ_[p])‖ := by
    have hz : Ideal.Quotient.mk (Ideal.span {(p : unitBallSubring ℂ_[p])})
        (fontaineTheta (unitBallSubring ℂ_[p]) p q - (q.coeff 0).untilt) = 0 := by
      rw [map_sub, mk_fontaineTheta, PreTilt.mk_untilt_eq_coeff_zero, sub_self]
    rw [unitBallSubring_mk_eq_zero_iff_norm_le] at hz
    simpa [untiltHom_apply] using hz
  have hlt : ‖(p : ℂ_[p])‖ < ‖untiltHom p (q.coeff 0)‖ := by
    rw [hnu, padicComplex_norm_prime₄, ← Real.rpow_neg_one]
    apply Real.rpow_lt_rpow_of_exponent_lt hp1r
    have h2 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith
    have : 1 / ((p : ℝ) - 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  show ‖((fontaineTheta (unitBallSubring ℂ_[p]) p q : unitBallSubring ℂ_[p]) : ℂ_[p])‖ = _
  have e : ((fontaineTheta (unitBallSubring ℂ_[p]) p q : unitBallSubring ℂ_[p]) : ℂ_[p]) =
      untiltHom p (q.coeff 0) + (((fontaineTheta (unitBallSubring ℂ_[p]) p q : unitBallSubring ℂ_[p]) : ℂ_[p]) -
        untiltHom p (q.coeff 0)) := by ring
  have hdl := lt_of_le_of_lt hmod hlt
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hdl.ne', max_eq_left hdl.le, hnu]

variable (p) in
theorem kummerCoboundarySolutionUnique_holds (hp3 : 3 ≤ p) : kummerCoboundarySolutionUnique p := by
  intro δ δ' hd hd'
  obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.PadicGaloisTowers.Top.latticeTateCondition_rankOneTateTwistBase p hp3 ⊤ isOpen_univ
  have h := hcT 0 (δ - δ') (Subfield.mem_top _) 0 (fun σ _ _ => by
    have e1 := hd (σ : padicInertiaSubgroup p)
    have e2 := hd' (σ : padicInertiaSubgroup p)
    have e : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) * (σ : padicInertiaSubgroup p) • (δ - δ') - (δ - δ') = 0 := by
      rw [padicInertiaSubgroup_smul_sub]
      linear_combination e1 - e2
    exact le_of_eq ((congrArg norm e).trans norm_zero))
  rw [mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂
