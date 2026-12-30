import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero SymmetricPowerDeduction.Loc Matrix Polynomial
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.WhittakerTypeLFactors ClassFieldsTheory.H
open AutomorphicComparison (Rp GLv)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Loc
variable {x : Pt} {ψ : AddChar x.K Circle} {ω χ χ' : x.Kˣ →* ℂˣ} {Φ : (Fin 1 → x.K) → ℂ}
abbrev dt (g : GLv (Fin 1) x.v) : x.Kˣ := GeneralLinearGroup.det g
def TateZetaIntegral (ω : x.Kˣ →* ℂˣ) (Φ : (Fin 1 → x.K) → ℂ) (s : ℂ) : ℂ :=
  intN fun g : GLv (Fin 1) x.v => ω (dt g) * Φ (fun _ => dt g) * (‖g.val.det‖ : ℂ) ^ s
def co (ω : x.Kˣ →* ℂˣ) (Φ : (Fin 1 → x.K) → ℂ) (μ : ℤ) : ℂ := ∫ k : IntegralGLSubgroup x.v (Fin 1),
  ω (unif x.v ^ μ * dt k.1) * Φ (fun _ => (unif x.v ^ μ * dt k.1 : x.Kˣ)) ∂normalizedHaar _ Set.univ
theorem od_dt_integral_eq_zero (k : IntegralGLSubgroup x.v (Fin 1)) : od (dt k.1) = 0 := od_eq_of_norm_eq₂ (by simpa using (mem_integralGL_iff_norm_det.1 k.2).2)
theorem od_unif_zpow_mul_dt (μ : ℤ) (k : IntegralGLSubgroup x.v (Fin 1)) : od (unif x.v ^ μ * dt k.1) = μ := by
  rw [completion_ord_mul, completion_ord_zpow, od_uniformizer, od_dt_integral_eq_zero]; simp
theorem X0 (s) : Xs x.v s ≠ 0 := fun e => by simpa [e] using residueCard_cpow_mul_negPow (v := x.v) s
theorem tateZetaIntegral_eq_tsum (s) : TateZetaIntegral ω Φ s = ∑' μ : ℤ, co ω Φ μ * Xs x.v s ^ μ := by
  rw [TateZetaIntegral, intN, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun μ => ?_
  have e : dt (tμ 1 x.v ((Equiv.funUnique (Fin 1) ℤ).symm μ)) = unif x.v ^ μ := Units.ext ((tμ_det _).trans (by simp))
  rw [co, ← integral_mul_const, show δnh x.v ((Equiv.funUnique (Fin 1) ℤ).symm μ) = 1 by simp [δnh]]
  simp only [one_pow, inv_one, Complex.ofReal_one, one_mul]
  refine congrArg _ (funext fun k => ?_)
  have e' : dt (tμ 1 x.v ((Equiv.funUnique (Fin 1) ℤ).symm μ) * k.1) = unif x.v ^ μ * dt k.1 := by rw [← e]; exact map_mul _ _ _
  have := nt_eq_zpow_of_norm_eq (v := x.v) (norm_eq_qv_zpow_neg_od (unif x.v ^ μ * dt k.1)) s
  rw [od_unif_zpow_mul_dt, ← _root_.inv_zpow', ← Complex.cpow_neg] at this
  rw [Xs, ← this, ← e']; rfl
theorem co_const {μ c} (h : ∀ a : x.Kˣ, od a = μ → ω a * Φ (fun _ => a) = c) : co ω Φ μ = c := by
  have : LocallyCompactSpace (IntegralGLSubgroup x.v (Fin 1)) := locallyCompactSpace_closed_subgroup integralGLSubgroup_compact.isClosed
  have : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup x.v (Fin 1)) Set.univ) := haarN_univ_prob
  rw [co, funext fun k => h _ (od_unif_zpow_mul_dt μ k), integral_const, probReal_univ, one_smul]
theorem co_ram (h : Continuous ω) (c : cond x ω ≠ 0) {μ b} (hΦ : ∀ a : x.Kˣ, od a = μ → Φ (fun _ => a) = b) : co ω Φ μ = 0 := by
  obtain ⟨u, hu, h1⟩ : ∃ u ∈ CompletionUnits x.v, ω u ≠ 1 := by simpa [cond_zero h] using c
  have m : (dg fun _ => u : GLv (Fin 1) x.v) ∈ IntegralGLSubgroup x.v (Fin 1) := diagonal_mem_integralGL_iff.2 fun _ => by rw [norm_eq_qv_zpow_neg_od, mem_completionUnits_iff_ord.1 hu]; simp
  have d : dt (dg fun _ => u : GLv (Fin 1) x.v) = u := Units.ext (by simp [diagonalGL_val])
  rw [co, funext fun k => congrArg _ (hΦ _ (od_unif_zpow_mul_dt μ k))]
  have := integral_mul_left_eq_self (μ := normalizedHaar (IntegralGLSubgroup x.v (Fin 1)) Set.univ)
    (fun k => (ω (unif x.v ^ μ * dt k.1) : ℂ) * b) ⟨_, m⟩
  have e : ∀ k : IntegralGLSubgroup x.v (Fin 1), (ω (unif x.v ^ μ * dt ((⟨_, m⟩ : IntegralGLSubgroup x.v (Fin 1)) * k).1) : ℂ) * b =
      ω u * (ω (unif x.v ^ μ * dt k.1) * b) := fun k => by
    rw [show dt ((⟨_, m⟩ : IntegralGLSubgroup x.v (Fin 1)) * k).1 = u * dt k.1 from (map_mul _ _ _).trans (congrArg (· * _) d)]
    simp only [map_mul, Units.val_mul]; ring
  simp only [e, integral_const_mul] at this
  by_contra n
  exact h1 (Units.ext (mul_right_cancel₀ n (this.trans (one_mul _).symm)))
def P0 (ω : x.Kˣ →* ℂˣ) : ℂ[X] := 1 - C (al ω) * X
theorem P0_ev (z) : (P0 ω).eval z = 1 - al ω * z := by simp [P0]
theorem nrm_c (a : x.Kˣ) : ‖(fun _ => a : Fin 1 → x.K)‖ = qv x.v ^ (-od a) := by rw [pi_norm_const, norm_eq_qv_zpow_neg_od]
theorem quot_all (h : Continuous ω) (hΦ : Φ ∈ SchwartzBruhatSpace 1 x.v) : ∃ e, Quot x.v (P0 ω) (TateZetaIntegral ω Φ) e := by
  obtain ⟨R, hR⟩ := (hΦ.2.isCompact.isBounded).subset_closedBall 0
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((IsLocallyConstant.iff_eventually_eq _).1 hΦ.1 0)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt R (q1 x)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt r⁻¹ (q1 x)
  have q := residueCard_pos₃ x.v
  have h0 : ∀ μ < -(M : ℤ), co ω Φ μ = 0 := fun μ l => co_const fun a e => by
    rw [image_eq_zero_of_notMem_tsupport (f := Φ) fun m => ?_, mul_zero]
    have := mem_closedBall_zero_iff.1 (hR m)
    rw [nrm_c, e] at this
    exact (hM.trans_le ((zpow_natCast _ M).symm.trans_le (zpow_le_zpow_right₀ (q1 x).le (by omega)))).not_ge this
  have h1 : ∀ (k : ℕ) (a : x.Kˣ), od a = N + k → Φ (fun _ => a) = Φ 0 := fun k a e => hr (by
    rw [dist_zero_right, nrm_c, e]
    refine (zpow_le_zpow_right₀ (q1 x).le (show -((N : ℤ) + k) ≤ -N by omega)).trans_lt ?_
    rw [_root_.zpow_neg, zpow_natCast]; exact inv_lt_of_inv_lt₀ r0 hN)
  obtain ⟨c, hc⟩ : ∃ c, ∀ k : ℕ, co ω Φ (N + k) = c * al ω ^ k := by
    by_cases c : cond x ω = 0
    · refine ⟨al ω ^ N * Φ 0, fun k => co_const fun a e => ?_⟩
      rw [h1 k a e, unr_eq ((cond_zero h).1 c) (od_uniformizer x), e, al, if_pos c, ← Nat.cast_add, zpow_natCast]
      push_cast; ring
    · exact ⟨0, fun k => by rw [co_ram h c (h1 k), zero_mul]⟩
  refine ⟨fun s => (∑ μ ∈ Finset.Ico (-M : ℤ) N, co ω Φ μ * Xs x.v s ^ μ) * (P0 ω).eval (Xs x.v s) + c * Xs x.v s ^ (N : ℤ),
    quot_iff.2 ⟨((laurent_finset_sum₂ _ fun μ => (isLaurentPolynomialIn_const _).mul (laurent_residuePower_zpow μ)).mul (isLaurentPolynomialIn_eval _)).add ((isLaurentPolynomialIn_const c).mul (laurent_residuePower_zpow _)),
      (small (x := x) (al ω)).mono fun s k => ?_⟩⟩
  rw [tateZetaIntegral_eq_tsum, P0_ev, ser (by omega) h0 hc k (X0 s)]
theorem phi_val (h : Continuous ω) (a : x.Kˣ) : ω a * phi ω a = if 0 ≤ od a then al ω ^ (od a).toNat else 0 := by
  by_cases c : cond x ω = 0
  · simp only [phi, al, if_pos c, ClassFieldsTheory.H.ind, completion_valued_eq_exp_neg_ord₂, exp_le_exp, neg_nonpos]
    split_ifs with l
    · rw [unr_eq ((cond_zero h).1 c) (od_uniformizer x), mul_one, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg l]
    · simp
  · simp only [phi, al, if_neg c, ClassFieldsTheory.H.sh, completion_valued_eq_exp_neg_ord₂, WithZero.exp_inj, neg_eq_zero, invCharacterExtendZero_coe]
    rcases lt_trichotomy (od a) 0 with l | l | l
    · simp [l.ne, l.not_ge]
    · simp [l]
    · simp [l.ne', l.le, l]
theorem quot_test (h : Continuous ω) (c : ℂ) (γ : x.Kˣ) : Quot x.v (P0 ω) (TateZetaIntegral ω fun y => c * phi ω (γ * y 0))
    fun s => c * (ω γ : ℂ)⁻¹ * Xs x.v s ^ (-od γ) := by
  refine quot_iff.2 ⟨(isLaurentPolynomialIn_const _).mul (laurent_residuePower_zpow _), (small (x := x) (al ω)).mono fun s k => ?_⟩
  have e : ∀ μ, co ω (fun y => c * phi ω (γ * y 0)) μ =
      c * (ω γ : ℂ)⁻¹ * if 0 ≤ od γ + μ then al ω ^ (od γ + μ).toNat else 0 := fun μ => co_const fun a e => by
    rw [← e, ← completion_ord_mul, ← phi_val h]
    simp only [map_mul, Units.val_mul]; field_simp
  rw [tateZetaIntegral_eq_tsum, P0_ev, ser (M := -od γ) (N := -od γ) (c := c * (ω γ : ℂ)⁻¹) le_rfl (fun μ l => by rw [e, if_neg (by omega), mul_zero])
    (fun k => by rw [e, if_pos (by omega)]; simp) k (X0 s)]
  simp
theorem phi_mem_schwartzBruhat (h : Continuous ω) : (fun y => phi ω (y 0)) ∈ SchwartzBruhatSpace 1 x.v := by
  have l := hasSupportAndPeriodLevel_characterTestFunction h
  refine ⟨IsLocallyConstant.comp_continuous (g := phi ω) ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) (continuous_apply 0),
    HasCompactSupport.intro (vec_ball_compact (qv x.v ^ (cond x ω + 1 : ℤ))) fun y hy => by_contra fun e => hy ?_⟩
  · filter_upwards [((open_le x.v (-(cond x ω + 1 : ℤ))).preimage (continuous_sub_right y)).mem_nhds (x := y) (by simp)] with z hz
    simpa using l.1 y _ hz
  · have := l.2 _ e
    refine (pi_norm_le_iff_of_nonneg (zpow_pos (residueCard_pos₃ _) _).le).2 fun i => ?_
    rw [Subsingleton.elim i 0]
    by_cases z : y 0 = 0
    · rw [z, norm_zero]; exact (zpow_pos (residueCard_pos₃ _) _).le
    · have a := norm_eq_qv_zpow_neg_od (Units.mk0 _ z)
      have b := completion_valued_eq_exp_neg_ord₂ (Units.mk0 _ z)
      simp only [Units.val_mk0] at a b
      rw [b, exp_le_exp] at this
      rw [a]; exact zpow_le_zpow_right₀ (q1 x).le this
theorem quot_tateZetaIntegral_phi (h : Continuous ω) : Quot x.v (P0 ω) (TateZetaIntegral ω fun y => phi ω (y 0)) 1 := by
  have := quot_test h 1 1
  simp only [od, Units.val_one, map_one, log_one, neg_zero, one_mul, inv_one, zpow_zero] at this
  exact this
theorem genL_eq_P0 (h : Continuous ω) {I P} (G : GeneratesLFactorIdeal x.v I P) (a : ∀ Ψ ∈ I, ∃ Φ ∈ SchwartzBruhatSpace 1 x.v, Ψ = TateZetaIntegral ω Φ)
    (b : (TateZetaIntegral ω fun y => phi ω (y 0)) ∈ I) : P = P0 ω := by
  have G' : GeneratesLFactorIdeal x.v I (P0 ω) := ⟨by simp [P0], fun Ψ m => by obtain ⟨Φ, p, rfl⟩ := a Ψ m; exact quot_all h p,
    _, Submodule.subset_span b, quot_tateZetaIntegral_phi h⟩
  exact eq_of_dvd (lGenerator_dvd_of_subset G G' le_rfl) (lGenerator_dvd_of_subset G' G le_rfl) G.1 G'.1
variable {ρ ρ' : Rp (GLv (Fin 1) x.v)}
def wf (χ : x.Kˣ →* ℂˣ) (c : ℂ) (g : GLv (Fin 1) x.v) : ℂ := c * χ (dt g)
theorem mem_whittaker_iff_eq_wf (i : IsIsomorphicRep ρ (chr x χ)) {W} : W ∈ Wh ρ ψ ↔ ∃ c, W = wf χ c := by
  constructor
  · intro h
    obtain ⟨Λ, -, y, rfl⟩ := Ld.whittakerModel_subset_of_iso₂ (Lc.RIso.symm i) h
    exact ⟨Λ y, funext fun g => by
      show Λ ((χ (dt g) : ℂ) • y) = _
      rw [map_smul, smul_eq_mul, mul_comm]; rfl⟩
  · rintro ⟨c, rfl⟩
    refine Ld.whittakerModel_subset_of_iso₂ i ⟨LinearMap.id, fun u hu y => ?_, c, funext fun g => mul_comm c _⟩
    obtain rfl : u = 1 := Units.ext (Matrix.ext fun a b => hu a b (Subsingleton.elim b a).le)
    simp [supA]
theorem tilde_whittaker_eq_inv (c) : tilde (wf χ c) = wf χ⁻¹ c := funext fun g => by
  have : dt (Jn 1 _ * invTranspose g) = (dt g)⁻¹ := by
    rw [← map_inv]
    exact Units.ext (by simp [invTranspose, Jn_val, det_fin_one, Matrix.mul_apply])
  rw [LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.tilde_eq_antidiagonal_mul_inverseTranspose, wf, this]; simp [wf]
theorem psiE_eq_tateZetaIntegral (c c') : PsiE (wf χ c) (wf χ' c') Φ = TateZetaIntegral (χ * χ') ((c * c') • Φ) := funext fun s =>
  congrArg intN (funext fun g => by
    have : eA 1 _ ᵥ* g.val = fun _ => (dt g : x.K) := funext fun i => by
      simp [eA, vecMul, dotProduct, Subsingleton.elim i 0, det_fin_one]
    simp only [this, wf, MonoidHom.mul_apply, Units.val_mul, Pi.smul_apply, smul_eq_mul]; ring)
theorem k (y : x.K) (m : ℤ) : ‖y‖ ≤ qv x.v ^ m ↔ Valued.v y ≤ exp m := by
    by_cases z : y = 0
    · simp [z, (zpow_pos (residueCard_pos₃ x.v) m).le]
    · have a := norm_eq_qv_zpow_neg_od (Units.mk0 _ z)
      have b := completion_valued_eq_exp_neg_ord₂ (Units.mk0 _ z)
      simp only [Units.val_mk0] at a b
      rw [a, b, exp_le_exp, zpow_le_zpow_iff_right₀ (q1 x)]
theorem selfDualVolume_eq (g : GoodPsi x ψ) : selfDualVolume₂ ψ = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2) := by
  have : IsGreatest {r : ℝ | ∃ a : x.K, ‖a‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1} (qv x.v ^ nPsi x ψ) := by
    obtain ⟨a, ha⟩ := ex_val x (nPsi x ψ)
    refine ⟨⟨a, norm_of_val _ ha, fun y hy => psi_one g ((k _ _).1 hy)⟩, ?_⟩
    rintro _ ⟨b, rfl, hb⟩
    by_cases z : b = 0
    · simp [z, (zpow_pos (residueCard_pos₃ x.v) _).le]
    · obtain ⟨m, hm⟩ := exists_norm_zpow z
      rw [hm] at hb ⊢
      exact zpow_le_zpow_right₀ (q1 x).le ((WeilGroupRankOne.psi.additiveCharacterLevel x ψ g m).1 fun y hy => hb y ((k _ _).2 hy))
  rw [selfDualVolume₂, this.csSup_eq, residueCard_cast_eq, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ _).le]
  congr 1; ring
theorem hat_eq (g : GoodPsi x ψ) (f : x.K → ℂ) (y) :
    hat ψ (fun z : Fin 1 → x.K => f (z 0)) y = ∫ z, f z * ψ (z * y 0) ∂sd x ψ := by
  have S := WeilGroupRankOne.psi.sd x ψ g
  have := S.1
  have p : 0 < selfDualVolume₂ ψ := selfDualVolume_eq g ▸ Real.rpow_pos_of_pos (q_pos x) _
  haveI : BorelSpace x.K := ⟨rfl⟩
  haveI : ((selfDualVolume₂ ψ).toNNReal • integralVectorHaar 1 x.v).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ (by simpa using p)
  let e : (Fin 1 → x.K) ≃ₜ+ x.K := { AddEquiv.piUnique fun _ => x.K with
    continuous_toFun := continuous_apply 0, continuous_invFun := continuous_pi fun _ => continuous_id }
  have f1 : sd x ψ x.O ≠ ⊤ := (compact_O x.v).measure_lt_top.ne
  have e1 : sd x ψ x.O = ENNReal.ofReal (selfDualVolume₂ ψ) := by rw [selfDualVolume_eq g, ← S.2, Measure.real, ENNReal.ofReal_toReal f1]
  rw [← (Ld.map_eq_and_integral_comp_of_measure_preimage e (μ := (selfDualVolume₂ ψ).toNNReal • integralVectorHaar 1 x.v) (μ' := sd x ψ) (B := x.O) (compact_O x.v).measurableSet (by
    rw [e1, Measure.smul_apply, show e ⁻¹' x.O = {z | ‖z‖ ≤ 1} from Set.ext fun z => by
      rw [vec_ball_eq zero_le_one]
      simp only [Fin.forall_fin_one, Set.mem_setOf_eq]
      exact ((k _ 0).symm.trans (by rw [zpow_zero]; rfl)), vectorVolume_unitBall]
    simp [ENNReal.ofReal, ENNReal.smul_def]) (by rw [e1]; simpa using p) f1 _).2, integral_smul_nnreal_measure, AutomorphicRepresentationsGL.hat]
  simp only [pow_one, dotProduct, Finset.univ_unique, Finset.sum_singleton, NNReal.smul_def, Real.coe_toNNReal _ p.le, Complex.real_smul]
  rfl
theorem tate11 (hD : DeligneEpsilonExistsUnique₂) : Tate11 := fun x χ χ' ρ ρ' ψ h h' i i' g => by
  have hm : Continuous ⇑(χ * χ') := h.mul h'
  have A : ∀ P, GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, ∃ Φ ∈ SchwartzBruhatSpace 1 x.v, Ψ = PsiE W W' Φ} P → P = P0 (χ * χ') :=
    fun P G => genL_eq_P0 hm G (by
      rintro _ ⟨W, a, W', b, Φ, c, rfl⟩
      obtain ⟨c1, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 a
      obtain ⟨c2, rfl⟩ := (mem_whittaker_iff_eq_wf i').1 b
      exact ⟨_, (SchwartzBruhatSpace 1 x.v).smul_mem _ c, psiE_eq_tateZetaIntegral _ _⟩)
      ⟨_, (mem_whittaker_iff_eq_wf i).2 ⟨1, rfl⟩, _, (mem_whittaker_iff_eq_wf i').2 ⟨1, rfl⟩, _, phi_mem_schwartzBruhat hm, by rw [psiE_eq_tateZetaIntegral]; simp⟩
  have mi : χ⁻¹ * χ'⁻¹ = (χ * χ')⁻¹ := MonoidHom.ext fun a => by simp [mul_comm]
  have hi : Continuous ⇑(χ * χ')⁻¹ := hm.inv
  have ev : ∀ {ω : x.Kˣ →* ℂˣ}, Continuous ω → ∀ s, evq x.v (P0 ω) s = ParameterLFactorInv (parameterOfQuasicharacter x ω) s := fun h s => by
    rw [linv h, evq, P0_ev]
  refine ⟨?_, ?_⟩
  · rintro P (⟨l, -⟩ | ⟨l, -⟩ | ⟨_, G⟩)
    exacts [absurd l (lt_irrefl _), absurd l (lt_irrefl _), A P G ▸ ev hm]
  rintro P Pd ε (⟨l, -⟩ | ⟨l, -⟩ | ⟨_, G, Gd, F⟩) s
  exacts [absurd l (lt_irrefl _), absurd l (lt_irrefl _), by
    obtain rfl := A P G
    obtain rfl : Pd = P0 (χ * χ')⁻¹ := genL_eq_P0 hi Gd (by
      rintro _ ⟨W, a, W', b, Φ, c, rfl⟩
      obtain ⟨c1, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 a
      obtain ⟨c2, rfl⟩ := (mem_whittaker_iff_eq_wf i').1 b
      exact ⟨_, (SchwartzBruhatSpace 1 x.v).smul_mem _ c, by rw [tilde_whittaker_eq_inv, tilde_whittaker_eq_inv, psiE_eq_tateZetaIntegral, mi]⟩)
      ⟨_, (mem_whittaker_iff_eq_wf i).2 ⟨1, rfl⟩, _, (mem_whittaker_iff_eq_wf i').2 ⟨1, rfl⟩, _, phi_mem_schwartzBruhat hi, by rw [tilde_whittaker_eq_inv, tilde_whittaker_eq_inv, psiE_eq_tateZetaIntegral, mi]; simp⟩
    refine ⟨ev hm s, ev hi s, ?_⟩
    obtain ⟨γ, hγ⟩ := ex_val x (-(cond x (χ * χ') + nPsi x ψ))
    replace hγ := completion_ord_eq_iff.2 hγ
    have := (WeilGroupRankOne.psi.sd x ψ g).1
    have := F _ ((mem_whittaker_iff_eq_wf i).2 ⟨1, rfl⟩) _ ((mem_whittaker_iff_eq_wf i').2 ⟨1, rfl⟩) _ (phi_mem_schwartzBruhat hm) 1 _
      (by rw [psiE_eq_tateZetaIntegral]; simpa using quot_tateZetaIntegral_phi hm) (by
        rw [tilde_whittaker_eq_inv, tilde_whittaker_eq_inv, psiE_eq_tateZetaIntegral, mi, funext (hat_eq g _), funext fun y : Fin 1 → x.K => phi_hat g hm hγ (y 0)]
        simpa only [mul_one, one_smul] using quot_test hi _ γ) s
    simp only [Nat.sub_self, pow_zero, one_mul, Pi.one_apply, mul_one] at this
    rw [← this, eps hD hm g, ← hγ, Xs, ← residueCard_cast_eq]
    have q := q_ne x
    rw [Complex.ofReal_natCast, neg_sub, Complex.cpow_sub _ _ q, Complex.cpow_one, Complex.cpow_neg, div_zpow, _root_.inv_zpow']
    have : (x.q : ℂ) ^ (-od γ) ≠ 0 := zpow_ne_zero _ q
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    field_simp]
end LocalCoefficients.Loc
