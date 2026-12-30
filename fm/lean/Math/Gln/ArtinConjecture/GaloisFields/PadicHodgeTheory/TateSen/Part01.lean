import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Hypotheses
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.FundamentalExactSequence

set_option autoImplicit false

open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.Z PadicHodge.G ArtinGaloisProofs.CrystallineDeRhamInclusion Ideal

namespace ArtinGaloisProofs.it3
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_G : ∃ G : AmaxWithCoefficients p ℤ_[p] →+* Acris p, ∀ z, cM p ℤ_[p] (G z) = (mφ p ℤ_[p]).M z := by
  have := acris_isAdicComplete_span_p (p := p)
  let e : Ainf p ≃+* AinfWithCoefficients p ℤ_[p] := RingEquiv.ofBijective (iR p ℤ_[p]) (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p))
  let g0 : AinfWithCoefficients p ℤ_[p] →+* Acris p := ((aC (p := p)).comp φA).toRingHom.comp e.symm.toRingHom
  have g0i : ∀ b, g0 (iR p _ b) = aC (φA b) := fun b => by
    change aC (φA (e.symm (e b))) = _
    rw [e.symm_apply_apply]
  obtain ⟨G, hG⟩ := ex_M (acris_eq_zero_of_p_mul_eq_zero₂ (p := p)) g0 fun b hb => by rw [g0i]; exact φJ hb
  refine ⟨G, fun z => ?_⟩
  have e1 : ∀ r, cM p _ (G (aM p _ r)) = (mφ p _).M (aM p _ r) := fun r => by
    obtain ⟨b, rfl⟩ := e.surjective r
    change cM p _ (G (aM p _ (iR p _ b))) = (mφ p _).M (aM p _ (iR p _ b))
    rw [hG, g0i, Mor.M_alg, Mor.morphism_map_ainf]
    exact cM_alg _
  have nz : ∀ (n : ℕ) (x : AmaxWithCoefficients p ℤ_[p]), (p : AmaxWithCoefficients p ℤ_[p]) ^ n * x = 0 → x = 0 := fun n x h => by
    refine amax_to_bmaxPlus_injective ((isUnit_p_bmaxPlusWithCoefficients.pow n).mul_right_eq_zero.1 ?_ |>.trans (map_zero _).symm)
    simpa using congrArg (mB p ℤ_[p]) h
  have e2 : ∀ y, cM p _ (G (m0 p _ y)) = (mφ p _).M (m0 p _ y) := fun y => by
    obtain ⟨n, hn⟩ := M0_rep y
    obtain ⟨j, -, e⟩ := hn n le_rfl
    have := e1 j
    rw [← m0_a0, ← e] at this
    simp only [map_mul, map_pow, map_natCast] at this
    exact sub_eq_zero.1 (nz n _ (by linear_combination this))
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  refine sub_eq_zero.1 (haus_dvd (p : AmaxWithCoefficients p ℤ_[p]) fun n => ?_)
  obtain ⟨y, c, hc⟩ := M_dense z n
  exact ⟨cM p _ (G c) - (mφ p _).M c, by simp [sub_eq_iff_eq_add'.1 hc, e2]; ring⟩

theorem exists_ringHom_Bcris_isUnit : ∃ G : B0 p →+* Bcris p, IsUnit (G (tB p _)) ∧
    ∀ z, βT ℤ_[p] (G z) = bT p _ ((mφ p _).B z) := by
  obtain ⟨G, hG⟩ := ex_G (p := p)
  let F : B0 p →+* Bcris p := IsLocalization.Away.lift (p : AmaxWithCoefficients p ℤ_[p])
    (g := (cB (p := p)).toRingHom.comp G) (by simpa using PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris)
  have hF : ∀ m, F (mB p _ m) = cB (G m) := IsLocalization.Away.lift_eq _ _
  have key : ∀ z, βT ℤ_[p] (F z) = bT p _ ((mφ p _).B z) := RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p])) (j := (βT ℤ_[p]).toRingHom.comp F)
      (k := (bT p _).comp (mφ p _).B) (RingHom.ext fun m => by
        change βT ℤ_[p] (F (mB p _ m)) = bT p _ ((mφ p _).B (mB p _ m))
        rw [hF, βT_c, hG, ← Mor.B_alg]))
  refine ⟨F, ?_, key⟩
  have hm : IsUnit (F (rB p _ (iR p _ (mu p)))) := by
    have h := mu_unit (good_φ.mu _ (show mu p ∈ muSet p from ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩))
    convert h using 1
    refine PeriodModulesAndTowers.PeriodRingRegularity.βT_inj ?_
    rw [key, βT_c, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
    exact congrArg (fun z => bT p _ (mB p _ z)) (cM_alg (φA (mu p))).symm
  exact ((t_mu (A := ℤ_[p])).map F).isUnit_iff.2 hm

theorem lift_fix {y : B1 p} (h : φT y = y) : ∃ b : Bcris p, φB b = b ∧ βT ℤ_[p] b = y := by
  obtain ⟨G, ht, hG⟩ := exists_ringHom_Bcris_isUnit (p := p)
  obtain ⟨d, w, hw⟩ := T_rep y
  obtain ⟨u, hu⟩ := ht.pow d
  have e : βT ℤ_[p] (G w * (↑u⁻¹ : Bcris p)) = y := by
    refine ((ht.pow d).map (βT ℤ_[p])).mul_left_cancel ?_
    rw [← map_mul, ← hu, mul_left_comm, Units.mul_inv, mul_one, hu, map_pow, hG, hG, ← φT_b, hw,
      map_mul, map_pow, h, φT_b]
  refine ⟨_, PeriodModulesAndTowers.PeriodRingRegularity.βT_inj ?_, e⟩
  rw [βT_φ, e, h]

theorem JB_eq_algHom_apply {κ : B1 p →ₐ[ℤ_[p]] BdR p} (hκ : ∀ z, κ (bT p _ z) = dD p (ιp z)) (b : Bcris p) :
    BcrisToBdR b = κ (βT ℤ_[p] b) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (BcrisToBdR (p := p)).toRingHom)
    (k := κ.toRingHom.comp (βT ℤ_[p]).toRingHom) (RingHom.ext fun a => by
      change BcrisToBdR (algebraMap (Acris p) (Bcris p) a) = κ (βT ℤ_[p] (cB a))
      rw [JB_algebraMap₂, βT_c, hκ]
      rfl)) b

theorem exists_pow_mul_eq_padicInt (c : ℚ_[p]) : ∃ (k : ℕ) (z : ℤ_[p]), (p : ℚ_[p]) ^ k * c = z := PeriodModulesAndTowers.PeriodRingRegularity.exists_pow_mul_eq_padicInt₂ c

theorem part1 {x : BdR p} (hx : x ∈ BcrisFrobeniusInvariants p) (hx' : x ∈ Bplus p) :
    ∃ (a : ℤ_[p]) (k : ℕ), (p : BdR p) ^ k * x = algebraMap ℤ_[p] (BdR p) a := by
  obtain ⟨κ, -, -, hκ⟩ := PeriodModulesAndTowers.PeriodRingRegularity.ex_κM (p := p)
  obtain ⟨b, hb, rfl⟩ := exists_BcrisToBdR_eq_of_mem_Be hx
  obtain ⟨v, hv⟩ := hx'
  obtain ⟨d, w, hw⟩ := T_rep (βT ℤ_[p] b)
  have hy : φT (βT ℤ_[p] b) = βT ℤ_[p] b := by rw [← βT_φ, mem_BeM_iff_frobenius_fixed.1 hb]
  have e : ιp w = Z.tD p ^ d * v := by
    refine dD_injective ?_
    rw [← hκ, hw, map_mul, map_pow, hκ, map_mul, map_pow, ← JB_eq_algHom_apply hκ, ← hv]
    rfl
  obtain ⟨a, ha⟩ := fs_T hy ⟨d, w, hw, ⟨v, e⟩⟩
  obtain ⟨k, z, hz⟩ := exists_pow_mul_eq_padicInt a
  refine ⟨z, k, ?_⟩
  rw [JB_eq_algHom_apply hκ, ha, ← κ.commutes z, show algebraMap ℤ_[p] (B1 p) z = bT p _ (zB p _ z) from rfl,
    ← qB_coe_eq_zB, ← hz]
  simp only [map_mul, map_pow, map_natCast]

theorem approx (h : ℕ) (v : BdRPlus p) : ∃ z : B0 p,
    (mφ p _).B z = (p : B0 p) ^ h * z ∧ Z.tD p ^ h ∣ ιp z - v := by
  obtain ⟨c, r, d, hr⟩ := PadicHodge.G.D_bdd v h
  obtain ⟨c', hc⟩ := exists_frobenius_eigenvector_amax_xi_pow_dvd_sub (coef_padicInt₂ (p := p)) h
  obtain ⟨z, hz, hd⟩ := hc (iR p _ r)
  obtain ⟨u, hu⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow (c' + c)
  refine ⟨↑u⁻¹ * mB p _ z, ?_, ?_⟩
  · refine u.isUnit.mul_left_cancel ?_
    rw [mul_left_comm (u : B0 p), Units.mul_inv_cancel_left]
    calc (u : B0 p) * (mφ p _).B (↑u⁻¹ * mB p _ z)
        = (mφ p _).B ((u : B0 p) * (↑u⁻¹ * mB p _ z)) := by
          rw [map_mul (mφ p ℤ_[p]).B (u : B0 p), hu, map_pow, map_natCast]
      _ = _ := by rw [Units.mul_inv_cancel_left, Mor.B_alg, hz, map_mul, map_pow, map_natCast]
  · refine (Z.associated_tBdRPlus_xi.pow_pow.dvd).trans ?_
    have e : (p : BdRPlus p) ^ (c' + c) * ιp ((↑u⁻¹ : B0 p) * mB p _ z) = ιp (mB p _ z) := by
      have := congrArg ιp (Units.mul_inv_cancel_left u (mB p ℤ_[p] z))
      rwa [map_mul, hu, map_pow, map_natCast] at this
    rw [← ((PadicHodge.G.isUnit_p_bdRPlus (p := p)).pow (c' + c)).dvd_mul_left, mul_sub, e]
    obtain ⟨D, hD⟩ : xiBdRPlus p ^ h ∣ ιp (mB p _ z) - (p : BdRPlus p) ^ c' * aD p r := by
      rw [← map_dvd_iff eD, map_pow, map_sub, map_mul, map_pow, map_natCast]
      change jD p _ (xiBdRPlus p) ^ h ∣ jD p _ (ιp _) - _ * jD p _ (aD p r)
      rwa [jD_iota_eq_io, jD_xB_eq_xiD, jD_aD_eq_rD_iR]
    refine ⟨D - (p : BdRPlus p) ^ c' * d, ?_⟩
    rw [pow_add]
    linear_combination hD - (p : BdRPlus p) ^ c' * hr

theorem part2 (x : BdR p) : ∃ b ∈ BcrisFrobeniusInvariants p, b - x ∈ Bplus p := by
  obtain ⟨κ, -, -, hκ⟩ := PeriodModulesAndTowers.PeriodRingRegularity.ex_κM (p := p)
  have := D_loc (p := p)
  obtain ⟨⟨v0, _, h, rfl⟩, hv0⟩ := IsLocalization.surj (Submonoid.powers (xiBdRPlus p)) x
  obtain ⟨U, hU⟩ := (Z.associated_tBdRPlus_xi (p := p)).symm.pow_pow (n := h)
  obtain ⟨z, hz, D, hD⟩ := approx h (v0 * (U : BdRPlus p))
  obtain ⟨y, hy⟩ : ∃ y : B1 p, bT p _ (tB p _) ^ h * y = bT p _ z :=
    ((tT_unit (p := p) (A := ℤ_[p])).pow h).dvd.imp fun _ e => e.symm
  have hf : φT y = y := by
    refine (((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).map (bT p _)).pow h).mul_left_cancel ?_
    refine (tT_unit.pow h).mul_left_cancel ?_
    have := congrArg (φT (p := p)) hy
    rw [map_mul, map_pow, φT_b, t_phi, φT_b, hz, map_mul, map_mul, map_pow, map_natCast, ← hy, mul_pow] at this
    rw [map_natCast]
    linear_combination this
  obtain ⟨b, hb, hby⟩ := lift_fix hf
  refine ⟨BcrisToBdR b, JB_mem_Be (mem_BeM_iff_frobenius_fixed.2 hb), D, ?_⟩
  change dD p D = _
  refine ((isUnit_dD_xB.pow h).mul (U.isUnit.map (dD p))).mul_left_cancel ?_
  have e : dD p (Z.tD p) ^ h * BcrisToBdR b = dD p (ιp z) := by
    rw [JB_eq_algHom_apply hκ, hby, ← hκ, ← hy, map_mul, map_pow, hκ]
    rfl
  have h1 := congrArg (dD p) hU
  have h2 := congrArg (dD p) hD
  simp only [map_mul, map_pow, map_sub] at h1 h2 hv0 e ⊢
  linear_combination -(1 : BdR p) * h2 - e + dD p (U : BdRPlus p) * hv0 - (BcrisToBdR b - dD p D) * h1

theorem fundamentalExactSequenceAlgebraic_holds : @ArtinGalois.TateSenFontaineInputs.FundamentalExactSequenceAlgebraic p _ :=
  ⟨fun _ h h' => part1 h h', part2⟩

end
end ArtinGaloisProofs.it3
