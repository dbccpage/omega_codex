import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.SupportStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.TwistsAndNonvanishing
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.ConductorOfProduct
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.E5 RankinSelbergTheory.LocalMatrixFourier
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
theorem pow_le_lin {s : ℝ} (a : 0 ≤ s) (b : s ≤ 1) (n : ℕ) : (1 + s) ^ n ≤ 1 + (2 ^ n - 1) * s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + s), mul_nonneg (sub_nonneg.2 this) (mul_nonneg a (sub_nonneg.2 b))]
theorem integralCosetSumBound_holds : IntegralCosetSumBound := fun K _ _ n => ⟨n + 2, fun σ hσ => ⟨fun v => (2 ^ n - 1) * (2 * qv v ^ (-(σ - n))),
  ((summable_residueCard_rpow_neg₂ (F := K) (by linarith)).mul_left 2).mul_left _, fun v X hX => by
  have q1 := one_lt_residueCard₇ v
  have q0 := residueCard_pos₃ v
  obtain ⟨t, ht⟩ : ∃ t, t = qv v ^ (-(σ - n)) := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ Real.rpow_pos_of_pos q0 _
  have t1 : t ≤ 1 / 2 := by
    rw [ht]
    refine (Real.rpow_le_rpow_of_exponent_le q1.le (show _ ≤ -1 by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos (two_le_residueCard₃ v)
  have b : ∀ a : Fin n, qv v ^ (n - 1 - (a : ℕ)) * ‖X‖ ≤ t := fun a => by
    rw [hX, ht, neg_sub, sub_eq_add_neg (n : ℝ), Real.rpow_add q0, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1.le (by omega)) (Real.rpow_pos_of_pos q0 _).le
  obtain ⟨-, h⟩ := hasSum_HI (v := v) (fun _ : Fin n => (‖X‖ : ℂ)) fun a => by
    rw [Complex.norm_real, norm_norm]; linarith [b a]
  have h2 : HasSum (fun i : HermiteFormIndex n v => ‖X ^ dgr i‖) (∏ a : Fin n, (1 - qv v ^ (n - 1 - (a : ℕ)) * ‖X‖)⁻¹) := by
    rw [← Complex.hasSum_ofReal]; push_cast
    simpa only [Finset.prod_pow_eq_pow_sum, norm_pow, Complex.ofReal_pow, dgr] using h
  refine ⟨h2.summable, ?_⟩
  beta_reduce
  rw [h2.tsum_eq, ← ht]
  refine le_trans ?_ (pow_le_lin (s := 2 * t) (by linarith) (by linarith) n)
  rw [← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun a _ => inv_nonneg.2 (by linarith [b a])) fun a _ => ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith [b a])]
  nlinarith [b a]⟩⟩
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {ω : (Fv K v)ˣ →* ℂˣ}
theorem setOf_isCongruentOneMatrix_eq_closedBall : {x : LocalMatrix₄ K v n | IsCongruentOneMatrix v m x} = Metric.closedBall (fun a b => (1 : Matrix (Fin n) (Fin n) (Fv K v)) a b) ((qv v)⁻¹ ^ m) :=
  Set.ext fun x => by simp only [mem_ofPred_eq, mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (q0 v m)]; rfl
theorem isCompact_setOf_isCongruentOneMatrix : IsCompact {x : LocalMatrix₄ K v n | IsCongruentOneMatrix v m x} := by rw [setOf_isCongruentOneMatrix_eq_closedBall]; exact isCompact_closedBall _ _
theorem coe_dU_eq_det {x : LocalMatrix₄ K v n} (h : (of x).det ≠ 0) : (dU x : Fv K v) = (of x).det := by rw [dU, dif_pos h]; rfl
theorem det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix (hm : 1 ≤ m) {x : LocalMatrix₄ K v n} (h : IsCongruentOneMatrix v m x) : (of x).det ≠ 0 ∧ ‖(of x).det‖ = 1 := by
  have h : ∀ a b, ‖(of x - 1 : Matrix _ _ _) a b‖ ≤ (qv v)⁻¹ ^ m := h
  obtain ⟨e, a, b⟩ := exists_det_one_add_eq_one_add_trace_add m (of x - 1) h
  rw [add_sub_cancel] at a
  exact ne_zero_and_norm_eq_one_of_norm_sub_one_lt_one (by rw [a, add_assoc, add_sub_cancel_left]
                                                           exact (nonarch_norm_add_le_of_le (tr_le m _ h) (b.trans (inv_qv_pow_le_inv_qv_pow_of_le v (by omega)))).trans_lt (inv_qv_pow_lt_one v hm))
theorem detCharCongruenceIndicator_sh (hm : 1 ≤ m) (c : Continuous ω) : ∃ M : ℕ, ∀ x z : LocalMatrix₄ K v n, (∀ a b, ‖z a b‖ ≤ (qv v)⁻¹ ^ M) →
    DetCharCongruenceIndicator v ω m (x + z) = DetCharCongruenceIndicator v ω m x := by
  obtain ⟨N, hN⟩ := LevelSatakeConductor.exists_trivialOnHigherUnits c
  have cA : IsCompact {x : LocalMatrix₄ K v n | IsCongruentOneMatrix v m x} := isCompact_setOf_isCongruentOneMatrix
  obtain ⟨δ, d0, hd⟩ := Metric.uniformContinuousOn_iff.1 (cA.uniformContinuousOn_of_continuous (f := fun x => (of x).det)
    (Continuous.matrix_det continuous_id).continuousOn) _ (pow_pos (inv_pos.2 (residueCard_pos₃ v)) N)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one d0 (inv_residueCard_lt_one₂ v)
  refine ⟨max M m, fun x z hz => ?_⟩
  have e := isCongruentOneMatrix_add_iff (x := x) fun a b => (hz a b).trans (inv_qv_pow_le_inv_qv_pow_of_le v (le_max_right M m))
  by_cases hx : IsCongruentOneMatrix v m x
  · have a := det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix hm hx
    have b := det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix hm (e.2 hx)
    have := hd _ (e.2 hx) _ hx (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact ((pi_norm_le_iff_of_nonneg (q0 v _)).2 fun a => (pi_norm_le_iff_of_nonneg (q0 v _)).2 fun b =>
        (hz a b).trans (inv_qv_pow_le_inv_qv_pow_of_le v (le_max_left M m))).trans_lt hM)
    have k := hN (dU (x + z) * (dU x)⁻¹) (by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_dU_eq_det a.1, coe_dU_eq_det b.1, norm_mul, norm_inv, a.2, b.2]; simp) (by
      rw [dist_eq_norm] at this
      have : ‖((of (x + z)).det - (of x).det) * ((of x).det)⁻¹‖ ≤ (qv v)⁻¹ ^ N := by
         rw [norm_mul, norm_inv, a.2, inv_one, mul_one]; exact this.le
      rwa [Units.val_mul, Units.val_inv_eq_inv_val, coe_dU_eq_det a.1, coe_dU_eq_det b.1, ← mul_inv_cancel₀ a.1, ← sub_mul])
    rw [map_mul, map_inv, mul_inv_eq_one] at k
    simp only [DetCharCongruenceIndicator, if_pos hx, if_pos (e.2 hx), k]
  · simp only [DetCharCongruenceIndicator, if_neg hx, if_neg (mt e.1 hx)]
theorem detCharCongruenceIndicator_lc (hm : 1 ≤ m) (c : Continuous ω) : IsLocallyConstant (DetCharCongruenceIndicator (n := n) v ω m) ∧ HasCompactSupport (DetCharCongruenceIndicator (n := n) v ω m) := by
  obtain ⟨M, h⟩ := detCharCongruenceIndicator_sh (n := n) hm c
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (K := {x | IsCongruentOneMatrix v m x})
    isCompact_setOf_isCongruentOneMatrix fun x hx => if_neg hx⟩
  filter_upwards [Metric.closedBall_mem_nhds x (pow_pos (inv_pos.2 (residueCard_pos₃ v)) M)] with y hy
  simpa using h x (y - x) fun a b => ((norm_le_pi_norm ((y - x) a) b).trans (norm_le_pi_norm (y - x) a)).trans
    (mem_closedBall_iff_norm.1 hy)
theorem continuous_pr_left (y : LocalMatrix₄ K v n) : Continuous fun x => pr x y :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (continuous_apply_apply a b).mul continuous_const
theorem continuous_pr_right₂ (x : LocalMatrix₄ K v n) : Continuous fun y => pr x y :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_apply_apply a b)
theorem hat_eq (Φ : LocalMatrix₄ K v n → ℂ) (y) : localMatrixFourierTransform v Φ y = ∫ x, Φ x * (psi v (pr x y) : ℂ) ∂localMatrixHaarMeasure v n := rfl
theorem hatSupp : HatSupp := by
  intro K _ _ v n ω m hm c
  have : BorelSpace (LocalMatrix₄ K v n) := ⟨rfl⟩
  have := isAddHaarMeasure_localMatrixHaarMeasure v n
  obtain ⟨M, h⟩ := detCharCongruenceIndicator_sh (n := n) hm c
  obtain ⟨a, b⟩ := detCharCongruenceIndicator_lc (n := n) hm c
  generalize DetCharCongruenceIndicator v ω m = Φ at h a b
  have cp : Continuous fun t : Fv K v => (psi v t : ℂ) := continuous_subtype_val.comp (psi_cont v)
  refine ⟨?_, qv v ^ (additiveConductorExponent v + M), fun y hy i j => up_le _ M fun t ht => ?_⟩
  · rw [funext (hat_eq Φ)]
    refine continuous_of_dominated (bound := fun x => ‖Φ x‖) (fun y => ?_) (fun y => .of_forall fun x => by
        rw [norm_mul, Circle.norm_coe, mul_one])
      (a.continuous.integrable_of_hasCompactSupport b).norm (.of_forall fun x => ?_)
    · exact (a.continuous.mul (cp.comp (continuous_pr_left y))).aestronglyMeasurable
    · exact continuous_const.mul (cp.comp (continuous_pr_right₂ x))
  have I := integral_add_right_eq_self (μ := localMatrixHaarMeasure v n) (fun x => Φ x * (psi v (pr x y) : ℂ)) (sg i j t)
  simp only [h _ _ (norm_sg_apply_le i j (q0 v M) (inv_residueCard_pow_eq_zpow v M ▸ ht)), pr_add_left₂, pr_sg_eq_mul_apply, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc,
    integral_mul_const] at I
  rw [hat_eq] at hy
  exact Circle.ext ((mul_eq_left₀ hy).1 I)
theorem indTw : IndTw := fun K _ _ c η e u l z t h => by
  rw [← Hecke.cusp_tw]
  refine ⟨fun w => ?_, fun w => ?_⟩
  · exact CuspFormTwists.ind_mul 1 1 (by simp) contDiffOn_const contDiffOn_const (CuspFormTwists.cH η)
      (fun g => by rw [CuspFormTwists.cH_jR]; exact congrArg Units.val (t _)) (CuspFormTwists.tw_mem' _ η) (by simp) (h.1 w)
  · exact CuspFormTwists.ind_mul 1 1 (by simp) contDiffOn_const contDiffOn_const (CuspFormTwists.cH η)
      (fun g => by rw [CuspFormTwists.cH_jC]; exact congrArg Units.val (t _)) (CuspFormTwists.tw_mem' _ η) (by simp) (h.2 w)
theorem gen_one {ρ : Rp (GLv (Fin 1) v)} [Nontrivial ρ.Y] (ψ) : Generic ρ ψ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
  obtain ⟨L, hL⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ y).1 hy)
  refine ⟨_, ⟨L, fun u hu y => ?_, y, rfl⟩, fun z => hL (by simpa using congrFun z 1)⟩
  rw [show u = 1 from Units.ext (Matrix.ext fun i j => hu i j (Subsingleton.elim j i).le)]
  simp [supA]
theorem twistedJPSSLocalFactorData_of_factors_exist (hF : FacEx) : TwistedJPSSLocalFactorData := fun k _ n π ω S α hn u h1 h2 => by
  have o := LocalCoefficients.BaseChangeRankOne.one_loc ω
  have g := fun v => (o v).good (Hecke.loc_cont ω v)
  have w := fun v => @gen_one _ _ _ v _ (o v).nt (psi v)
  have p := HeckeEigenvalueBound.good_gen hF hn u
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ (psi v) hn one_pos (p v).1 (g v) (psi_cont v) (psi_ne v) (p v).2 (w v)
  refine ⟨P, Pd, ε, C4.areFiniteLocalFactors_iff_isLocalFactorData.2 h, fun v hv => ?_, fun v hv => h2 v hv _ _ _ _ ((o v).iso (LocalCoefficients.BaseChangeRankOne.one_chr _)) (h v)⟩
  obtain ⟨a, b, c⟩ := le_unr hn one_pos (p v).1 (g v) (h1 v hv).1 (((o v).hecke (Hecke.loc_cont ω v) fun _ => (ω.loc v (unif v) : ℂ)).2 ⟨(h1 v hv).2.1, rfl⟩)
    (psi_cont v) (psi_ne v) (p v).2 (w v) (h v)
  exact ⟨a, b.trans (congrArg _ (funext fun _ => (Units.val_inv_eq_inv_val _).symm)), c (h1 v hv).2.2⟩
end RankinSelbergTheory.GodementJacquetArchimedean
