import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FontaineTheta.Statements

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.MultivariableSenOperator.Inst WittVector

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicComplex_natCast_prime_ne_zero₂ : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

theorem pFlatElement_untilt : ((pFlatElement p).untilt : ℂ_[p]) = p := by
  rw [pFlatElement, preTiltOfRootSystem_untilt]; rfl

theorem pFlatElement_ne : pFlatElement p ≠ 0 := by
  intro h
  have h1 := pFlatElement_untilt (p := p)
  rw [h] at h1
  have h0 : (0 : TiltIntegers p).untilt = 0 := Perfection.teichmuller_zero
  rw [h0] at h1
  exact padicComplex_natCast_prime_ne_zero₂ (by simpa using h1.symm)

theorem thetaKernelGenerator_coeff : (thetaKernelGenerator p).coeff 0 = pFlatElement p := by
  rw [thetaKernelGenerator, ← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply,
    teichmuller_coeff_zero, coeff_p_zero, sub_zero]

theorem thetaKernelGenerator_ne : thetaKernelGenerator p ≠ 0 := by
  intro h
  apply pFlatElement_ne (p := p)
  rw [← thetaKernelGenerator_coeff, h]
  simp

theorem theta_xi : fontaineTheta (unitBallSubring ℂ_[p]) p (thetaKernelGenerator p) = 0 := by
  rw [thetaKernelGenerator, map_sub, fontaineTheta_teichmuller, map_natCast, sub_eq_zero]
  apply Subtype.ext
  rw [pFlatElement_untilt]
  simp

theorem unitBall_noPTorsion : AbsoluteGrothendieck.GaussFields.H1.af1_NoPTorsion (unitBallSubring ℂ_[p]) p := by
  intro r h
  have h1 := congrArg (fun x : unitBallSubring ℂ_[p] => (x : ℂ_[p])) h
  simp only [Subring.coe_mul, Subring.coe_natCast, Subring.coe_zero] at h1
  apply Subtype.ext
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 padicComplex_natCast_prime_ne_zero₂
  · exact h2

theorem thetaKernelGenerator_isKerGen : AbsoluteGrothendieck.GaussFields.H1.af1_IsKerGen (unitBallSubring ℂ_[p]) p (thetaKernelGenerator p) := by
  refine ⟨theta_xi, fun x hx => ?_⟩
  rw [thetaKernelGenerator_coeff]
  apply preTilt_dvd_of_norm_untilt_le₂ pFlatElement_ne
  rw [pFlatElement_untilt]
  exact (preTilt_coeff_zero_eq_zero_iff padicComplex_natCast_prime_ne_zero₂ x).1 hx

theorem kerThetaEqSpanXi_holds : kerThetaEqSpanXi p :=
  AbsoluteGrothendieck.GaussFields.H1.af1_KerTheta_thm (unitBallSubring ℂ_[p]) p (thetaKernelGenerator p) unitBall_noPTorsion thetaKernelGenerator_isKerGen

theorem rootOfUnityTiltPow_add (z w : ℤ_[p]) : rootOfUnityTiltPow (z + w) = rootOfUnityTiltPow z * rootOfUnityTiltPow w := by
  have h0 : ‖compatRootOfUnity p 0 ^ z.appr 0 * compatRootOfUnity p 0 ^ w.appr 0‖ ≤ 1 := by
    rw [show compatRootOfUnity p 0 = 1 from rfl, one_pow, one_pow, mul_one, norm_one]
  have hrs : ∀ n, (compatRootOfUnity p (n + 1) ^ z.appr (n + 1) * compatRootOfUnity p (n + 1) ^ w.appr (n + 1)) ^ p =
      compatRootOfUnity p n ^ z.appr n * compatRootOfUnity p n ^ w.appr n := fun n => by
    rw [mul_pow, compatRootOfUnity_pow_appr_succ_pow z n, compatRootOfUnity_pow_appr_succ_pow w n]
  rw [rootOfUnityTiltPow, rootOfUnityTiltPow, rootOfUnityTiltPow]
  refine Eq.trans ?_ (preTiltOfRootSystem_mul (r := fun n => compatRootOfUnity p n ^ z.appr n)
    (s := fun n => compatRootOfUnity p n ^ w.appr n) (norm_compatRootOfUnity_pow_appr_le_one z) (compatRootOfUnity_pow_appr_succ_pow z)
    (norm_compatRootOfUnity_pow_appr_le_one w) (compatRootOfUnity_pow_appr_succ_pow w) h0 hrs)
  apply preTiltOfRootSystem_congr
  intro n
  show compatRootOfUnity p n ^ (z + w).appr n = compatRootOfUnity p n ^ z.appr n * compatRootOfUnity p n ^ w.appr n
  rw [← pow_add]
  apply compatRootOfUnity_pow_eq
  have h := map_add (PadicInt.toZModPow (p := p) n) z w
  rw [toZModPow_appr, toZModPow_appr, toZModPow_appr] at h
  rw [h]
  push_cast
  rfl

theorem rootOfUnityTiltPow_untilt (z : ℤ_[p]) : (rootOfUnityTiltPow z).untilt = 1 := by
  rw [rootOfUnityTiltPow, preTiltOfRootSystem_untilt]
  apply Subtype.ext
  show compatRootOfUnity p 0 ^ z.appr 0 = 1
  rw [show compatRootOfUnity p 0 = 1 from rfl, one_pow]

theorem tiltPowAdditiveUntiltOne_holds : tiltPowAdditiveUntiltOne p := ⟨rootOfUnityTiltPow_add, rootOfUnityTiltPow_untilt⟩

theorem teichmullerSubOneQuotient_spec {η : TiltIntegers p} (hη : η.untilt = 1) :
    teichmuller p η - 1 = thetaKernelGenerator p * teichmullerSubOneQuotient η := by
  have hk : teichmuller p η - 1 ∈ RingHom.ker (fontaineTheta (unitBallSubring ℂ_[p]) p) := by
    rw [RingHom.mem_ker, map_sub, fontaineTheta_teichmuller, hη, map_one, sub_self]
  rw [kerThetaEqSpanXi_holds, Ideal.mem_span_singleton'] at hk
  have hex : ∃ q, teichmuller p η - 1 = thetaKernelGenerator p * q := by
    obtain ⟨a, ha⟩ := hk
    exact ⟨a, by rw [← ha, mul_comm]⟩
  rw [teichmullerSubOneQuotient, dif_pos hex]
  exact Classical.choose_spec hex

theorem teichmullerSubOneQuotient_unique {η : TiltIntegers p} (hη : η.untilt = 1) (q : WittVector p (TiltIntegers p))
    (hq : teichmuller p η - 1 = thetaKernelGenerator p * q) : teichmullerSubOneQuotient η = q :=
  mul_left_cancel₀ thetaKernelGenerator_ne ((teichmullerSubOneQuotient_spec hη).symm.trans hq)

theorem thetaTiltLogAdditive_holds : thetaTiltLogAdditive p := by
  intro η η' hη hη'
  have hq : teichmuller p (η * η') - 1 =
      thetaKernelGenerator p * (teichmullerSubOneQuotient η * teichmuller p η' + teichmullerSubOneQuotient η') := by
    rw [map_mul, mul_add, ← mul_assoc, ← teichmullerSubOneQuotient_spec hη, ← teichmullerSubOneQuotient_spec hη']
    ring
  have hu : (η * η').untilt = 1 := by rw [map_mul, hη, hη', one_mul]
  rw [thetaTiltLog, teichmullerSubOneQuotient_unique hu _ hq, map_add, map_mul, fontaineTheta_teichmuller, hη', mul_one]
  rfl

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂
