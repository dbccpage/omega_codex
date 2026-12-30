import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FontaineTheta.KernelOfTheta
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.MultivariableSenOperator.Inst WittVector Ideal

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂

variable {p : ℕ} [hp : Fact p.Prime]

theorem thetaTiltLog_le (η : TiltIntegers p) : ‖thetaTiltLog η‖ ≤ 1 := unitBallSubring_norm_le _

theorem bounded_addHom_eq_mul_apply_one (f : ℤ_[p] → ℂ_[p]) (hadd : ∀ z w, f (z + w) = f z + f w)
    (hle : ∀ z, ‖f z‖ ≤ 1) (z : ℤ_[p]) : f z = (rankOneBaseCp p).ι z * f 1 := by
  let F : ℤ_[p] →+ ℂ_[p] := AddMonoidHom.mk' f hadd
  have hF : ∀ x, F x = f x := fun _ => rfl
  have hnat : ∀ (n : ℕ) (x : ℤ_[p]), f ((n : ℤ_[p]) * x) = (n : ℂ_[p]) * f x := by
    intro n x
    rw [← hF, ← hF, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hq0 : ‖(p : ℂ_[p])‖ < 1 := padicComplex_norm_prime_lt_one₄ p
  have key : ∀ N : ℕ, ‖f z - (rankOneBaseCp p).ι z * f 1‖ ≤ 2 * ‖(p : ℂ_[p])‖ ^ N := by
    intro N
    have hm := PadicInt.appr_spec N z
    rw [Ideal.mem_span_singleton'] at hm
    obtain ⟨y, hy⟩ := hm
    have hz : z = ((z.appr N : ℕ) : ℤ_[p]) * 1 + ((p ^ N : ℕ) : ℤ_[p]) * y := by
      push_cast
      linear_combination -hy
    have e1 : f z = ((z.appr N : ℕ) : ℂ_[p]) * f 1 + ((p ^ N : ℕ) : ℂ_[p]) * f y := by
      conv_lhs => rw [hz]
      rw [hadd, hnat, hnat]
    have e2 : (rankOneBaseCp p).ι z = ((z.appr N : ℕ) : ℂ_[p]) + ((p ^ N : ℕ) : ℂ_[p]) * (rankOneBaseCp p).ι y := by
      conv_lhs => rw [hz]
      simp
    have e3 : f z - (rankOneBaseCp p).ι z * f 1 = (p : ℂ_[p]) ^ N * (f y - (rankOneBaseCp p).ι y * f 1) := by
      rw [e1, e2]
      push_cast
      ring
    rw [e3, norm_mul, norm_pow]
    have h1 : ‖f y - (rankOneBaseCp p).ι y * f 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_one₀ (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one y) (norm_nonneg _) (hle 1)
      linarith [hle y]
    calc ‖(p : ℂ_[p])‖ ^ N * ‖f y - (rankOneBaseCp p).ι y * f 1‖ ≤ ‖(p : ℂ_[p])‖ ^ N * 2 :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg _) _)
      _ = _ := mul_comm _ _
  by_contra hne
  have hpos : 0 < ‖f z - (rankOneBaseCp p).ι z * f 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hpos) hq0
  have := key N
  linarith

theorem thetaTiltLogOfTiltPow_holds : thetaTiltLogOfTiltPow p := by
  intro z
  refine bounded_addHom_eq_mul_apply_one (fun z => thetaTiltLog (rootOfUnityTiltPow z)) (fun z w => ?_) (fun z => thetaTiltLog_le _) z
  show thetaTiltLog (rootOfUnityTiltPow (z + w)) = thetaTiltLog (rootOfUnityTiltPow z) + thetaTiltLog (rootOfUnityTiltPow w)
  rw [rootOfUnityTiltPow_add]
  exact thetaTiltLogAdditive_holds _ _ (rootOfUnityTiltPow_untilt z) (rootOfUnityTiltPow_untilt w)

theorem smul_pFlatElement (σ : padicInertiaSubgroup p) : σ • pFlatElement p = rootOfUnityTiltPow (kummerCocycleOfP p σ) * pFlatElement p := by
  have h0 : ‖compatRootOfUnity p 0 ^ (kummerCocycleOfP p σ).appr 0 * pPowerRootOfP p 0‖ ≤ 1 := by
    rw [show compatRootOfUnity p 0 = 1 from rfl, one_pow, one_mul]; exact norm_pPowerRootOfP_zero_le_one p
  have hrs : ∀ n, (compatRootOfUnity p (n + 1) ^ (kummerCocycleOfP p σ).appr (n + 1) * pPowerRootOfP p (n + 1)) ^ p =
      compatRootOfUnity p n ^ (kummerCocycleOfP p σ).appr n * pPowerRootOfP p n := fun n => by
    rw [mul_pow, compatRootOfUnity_pow_appr_succ_pow (kummerCocycleOfP p σ) n, pPowerRootOfP_succ]
  rw [tiltIntegers_smul_def, galoisHomTiltIntegers, pFlatElement, preTiltMap_flat, rootOfUnityTiltPow]
  refine Eq.trans ?_ (preTiltOfRootSystem_mul (r := fun n => compatRootOfUnity p n ^ (kummerCocycleOfP p σ).appr n)
    (s := pPowerRootOfP p) (norm_compatRootOfUnity_pow_appr_le_one _) (compatRootOfUnity_pow_appr_succ_pow _) (norm_pPowerRootOfP_zero_le_one p) pPowerRootOfP_succ h0 hrs)
  apply preTiltOfRootSystem_congr
  intro n
  exact kummerCocycleOfP_spec σ n

theorem smul_rootOfUnityTiltPow_one (σ : padicInertiaSubgroup p) : σ • rootOfUnityTiltPow (1 : ℤ_[p]) = rootOfUnityTiltPow (inertiaCyclotomicCharVal p σ) := by
  rw [tiltIntegers_smul_def, galoisHomTiltIntegers, rootOfUnityTiltPow, preTiltMap_flat, rootOfUnityTiltPow]
  apply preTiltOfRootSystem_congr
  intro n
  show σ • (compatRootOfUnity p n ^ (1 : ℤ_[p]).appr n) = compatRootOfUnity p n ^ (inertiaCyclotomicCharVal p σ).appr n
  have hz : σ • compatRootOfUnity p n = compatRootOfUnity p n ^ (PadicInt.toZModPow n (inertiaCyclotomicCharVal p σ)).val :=
    inertiaCyclotomicChar_cyc n _ (compatRootOfUnity_prim n).pow_eq_one σ
  rw [padicInertiaSubgroup_smul_pow, hz, ← pow_mul]
  apply compatRootOfUnity_pow_eq
  have h1 := map_mul (PadicInt.toZModPow (p := p) n) (inertiaCyclotomicCharVal p σ) 1
  rw [mul_one, map_one, mul_one] at h1
  push_cast
  rw [ZMod.natCast_zmod_val, ← toZModPow_appr, map_one, mul_one, toZModPow_appr]

theorem galoisActionOnPFlat_holds : galoisActionOnPFlat p := fun σ => ⟨smul_pFlatElement σ, smul_rootOfUnityTiltPow_one σ⟩

theorem theta_natural {R S : Type*} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : R)}) R]
    [IsAdicComplete (span {(p : S)}) S] (f : R →+* S) :
    (fontaineTheta S p).comp (WittVector.map (preTiltMap p f)) = f.comp (fontaineTheta R p) := by
  ext x
  have key : ∀ n : ℕ, (Ideal.Quotient.mk (span {(p : S)} ^ (n + 1))).comp
      ((fontaineTheta S p).comp (WittVector.map (preTiltMap p f))) =
      (Ideal.Quotient.mk (span {(p : S)} ^ (n + 1))).comp (f.comp (fontaineTheta R p)) := by
    intro n
    apply eq_of_apply_teichmuller_eq
    · refine ⟨n + 1, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk (span {(p : S)} ^ (n + 1))), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
    · intro y
      simp only [RingHom.coe_comp, Function.comp_apply, map_teichmuller,
        fontaineTheta_teichmuller, untilt_natural p]
  refine sub_eq_zero.mp (IsHausdorff.haus (I := span {(p : S)}) inferInstance _ fun n => ?_)
  rw [SModEq.sub_mem, sub_zero]
  simp only [smul_eq_mul, Ideal.mul_top]
  cases n with
  | zero => simp
  | succ n =>
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun (key n) x

theorem thetaGaloisEquivariant_holds : thetaGaloisEquivariant p := by
  intro σ x
  have h := RingHom.congr_fun (theta_natural (p := p)
    (unitBallEndOfIsometry (galoisRingEquivCp p σ) (galoisRingEquivCp_isom p σ))) x
  simp only [RingHom.coe_comp, Function.comp_apply] at h
  have h2 : galoisHomTiltIntegers p σ = preTiltMap p (unitBallEndOfIsometry (galoisRingEquivCp p σ) (galoisRingEquivCp_isom p σ)) := rfl
  rw [h2, h, unitBallEndOfIsometry_apply, galoisRingEquivCp_apply]

theorem thetaTiltLogGaloisRelation_holds : thetaTiltLogGaloisRelation p := by
  intro σ
  set W := WittVector.map (p := p) (galoisHomTiltIntegers p σ) with hW
  set ε := rootOfUnityTiltPow (1 : ℤ_[p])
  set η := rootOfUnityTiltPow (kummerCocycleOfP p σ)
  set κ := rootOfUnityTiltPow (inertiaCyclotomicCharVal p σ)
  have hWxi : W (thetaKernelGenerator p) = thetaKernelGenerator p * (1 + teichmullerSubOneQuotient η * teichmuller p (pFlatElement p)) := by
    have e : galoisHomTiltIntegers p σ (pFlatElement p) = η * pFlatElement p := smul_pFlatElement σ
    have h1 : W (thetaKernelGenerator p) = teichmuller p η * teichmuller p (pFlatElement p) - p := by
      rw [hW, thetaKernelGenerator, map_sub, map_teichmuller, map_natCast, e, map_mul]
    have h2 := teichmullerSubOneQuotient_spec (rootOfUnityTiltPow_untilt (kummerCocycleOfP p σ))
    rw [h1, mul_add, mul_one, ← mul_assoc, ← h2, thetaKernelGenerator]
    ring
  have hWe : W (teichmuller p ε - 1) = thetaKernelGenerator p * teichmullerSubOneQuotient κ := by
    have e : galoisHomTiltIntegers p σ ε = κ := smul_rootOfUnityTiltPow_one σ
    rw [hW, map_sub, map_teichmuller, map_one, e, teichmullerSubOneQuotient_spec (rootOfUnityTiltPow_untilt _)]
  have hc : (1 + teichmullerSubOneQuotient η * teichmuller p (pFlatElement p)) * W (teichmullerSubOneQuotient ε) = teichmullerSubOneQuotient κ := by
    apply mul_left_cancel₀ (thetaKernelGenerator_ne (p := p))
    rw [← hWe, teichmullerSubOneQuotient_spec (rootOfUnityTiltPow_untilt _), map_mul, hWxi]
    ring
  have ht := congrArg (fun x => ((fontaineTheta (unitBallSubring ℂ_[p]) p x : unitBallSubring ℂ_[p]) : ℂ_[p])) hc
  simp only [map_mul, map_add, map_one, fontaineTheta_teichmuller, Subring.coe_mul,
    Subring.coe_add, Subring.coe_one] at ht
  rw [hW, thetaGaloisEquivariant_holds, pFlatElement_untilt] at ht
  have hl1 : ((fontaineTheta (unitBallSubring ℂ_[p]) p (teichmullerSubOneQuotient η) : unitBallSubring ℂ_[p]) : ℂ_[p]) =
      (rankOneBaseCp p).ι (kummerCocycleOfP p σ) * thetaTiltLogEpsilon p := thetaTiltLogOfTiltPow_holds _
  have hl2 : ((fontaineTheta (unitBallSubring ℂ_[p]) p (teichmullerSubOneQuotient κ) : unitBallSubring ℂ_[p]) : ℂ_[p]) =
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * thetaTiltLogEpsilon p := thetaTiltLogOfTiltPow_holds _
  have hl3 : ((fontaineTheta (unitBallSubring ℂ_[p]) p (teichmullerSubOneQuotient ε) : unitBallSubring ℂ_[p]) : ℂ_[p]) =
      thetaTiltLogEpsilon p := rfl
  rw [hl1, hl2, hl3] at ht
  linear_combination ht

theorem inv_period_solves_coboundary_of_ne_zero (hL : thetaTiltLogEpsilon p ≠ 0) : invSolvesKummerCoboundary p := by
  intro σ
  have hrel := thetaTiltLogGaloisRelation_holds (p := p) σ
  set L := thetaTiltLogEpsilon p
  have hsL : σ • L ≠ 0 := by
    intro h
    apply hL
    have h' : galoisExtendCompletion (σ : padicAbsGaloisGroup p) L = 0 := h
    exact (map_eq_zero_iff _ (galoisExtendCompletion (σ : padicAbsGaloisGroup p)).injective).1 h'
  have hχ : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 :=
    ((Units.isUnit (inertiaCyclotomicChar p σ)).map (rankOneBaseCp p).ι).ne_zero
  have hinv : σ • ((p : ℂ_[p]) * L)⁻¹ = ((p : ℂ_[p]) * σ • L)⁻¹ := by
    show galoisExtendCompletion (σ : padicAbsGaloisGroup p) (((p : ℂ_[p]) * L)⁻¹) = ((p : ℂ_[p]) * galoisExtendCompletion (σ : padicAbsGaloisGroup p) L)⁻¹
    rw [map_inv₀, map_mul, map_natCast]
  rw [hinv]
  have hp0 := padicComplex_natCast_prime_ne_zero₂ (p := p)
  field_simp
  linear_combination (-1 : ℂ_[p]) * hrel

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.FontaineTheta₂
