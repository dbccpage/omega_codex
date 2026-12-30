import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.FourierUniqueness
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

def e1 (x : IdeleGroup₃ L) : AdelicRowVector L (Fin 1) := fun _ => ideleToAdele x
def w (N : ℕ) (k : ℝ) (x : IdeleGroup₃ L) : ℝ := wt N k (e1 x)
theorem w_nonneg (N k) (x : IdeleGroup₃ L) : 0 ≤ w N k x := RankinSelbergTheory.wt_nonneg _ _ _
theorem mv_sc (k : ℝ) (x : IdeleGroup₃ L) : mv (AutomorphicRepresentationsGL.scA x : GA L (Fin 1)) ^ (-k) = mv (1 : GA L (Fin 1)) ^ (-k) * Real.exp (-k * lg x) := by
  have e : x = aI (lg x) * (p1 x).1 := (RankinSelbergTheory.D.spI.right_inv x).symm
  have : (AutomorphicRepresentationsGL.scA x : GA L (Fin 1)) = AutomorphicRepresentationsGL.scA (aI (lg x)) * (AutomorphicRepresentationsGL.scA (p1 x).1 * 1) := by
    rw [mul_one, ← adelicScalar_mul, ← e]
  rw [this, RankinSelbergTheory.mv_a_pow, RankinSelbergTheory.mv_I1 (p1 x).2]
theorem act_e (a : Lˣ) (x : IdeleGroup₃ L) : RankinSelbergTheory.act (rv (fun _ : Fin 1 => (a : L))) (AutomorphicRepresentationsGL.scA x) = e1 (principalIdele₂ L a * x) := by
  rw [RankinSelbergTheory.act_scalarIdele]; funext i
  simp [e1, rv, map_mul, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, mul_comm]
theorem w_sum {r : ℝ} (hr : (dK L : ℝ) < r) : ∃ c ≥ (0 : ℝ), ∀ (N : ℕ), 0 < N → ∀ x : IdeleGroup₃ L,
    Summable (fun a : Lˣ => w N r (principalIdele₂ L a * x)) ∧ ∑' a : Lˣ, w N r (principalIdele₂ L a * x) ≤ c * N ^ r * Real.exp (-r * lg x) := by
  have h1 : RankinSelbergTheory.nd L (Fin 1) < r := by simpa [RankinSelbergTheory.nd] using hr
  obtain ⟨c, c0, h⟩ := RankinSelbergTheory.th_bd (K := L) (ι := Fin 1) h1
  have m0 := RankinSelbergTheory.mv_pos (1 : GA L (Fin 1))
  refine ⟨c * mv (1 : GA L (Fin 1)) ^ (-r), by positivity, fun N hN x => ?_⟩
  obtain ⟨s, b, -⟩ := h N 1 (fun y => (wt N r y : ℂ)) (AutomorphicRepresentationsGL.scA x) hN (RankinSelbergTheory.bd_wt N r)
  let f : Lˣ → {ξ : Fin 1 → L // ξ ≠ 0} := fun a => ⟨fun _ => (a : L), fun e => a.ne_zero (congrFun e 0)⟩
  have fi : Function.Injective f := fun a b e => Units.ext (congrFun (congrArg Subtype.val e) 0)
  have ev : ∀ a : Lˣ, ‖((wt N r (RankinSelbergTheory.act (rv (f a).1) (AutomorphicRepresentationsGL.scA x)) : ℝ) : ℂ)‖ = w N r (principalIdele₂ L a * x) := fun a => by
    rw [show (f a).1 = fun _ : Fin 1 => (a : L) from rfl, act_e, Complex.norm_real, Real.norm_of_nonneg (RankinSelbergTheory.wt_nonneg _ _ _)]; rfl
  have s' : Summable fun a : Lˣ => w N r (principalIdele₂ L a * x) := by
    simpa only [Function.comp_def, ev] using s.comp_injective fi
  refine ⟨s', ?_⟩
  have := tsum_comp_le_tsum_of_inj s (fun _ => norm_nonneg _) fi
  simp only [Function.comp_def, ev] at this
  refine this.trans (b.trans_eq ?_)
  rw [mv_sc]; ring
theorem e1_cont : Continuous (e1 : IdeleGroup₃ L → _) := continuous_pi fun _ => LocalHarmonicAnalysis.FlathNumberField.continuous_vI
theorem w_anti {N : ℕ} {k k' : ℝ} (h : k ≤ k') (x : IdeleGroup₃ L) : w N k' x ≤ w N k x := by
  unfold w wt; split_ifs
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (inf (e1 x))]) (by linarith)
  · exact le_rfl
theorem w_meas (N k) : Measurable (w N k : IdeleGroup₃ L → ℝ) := by
  have c0 : Continuous fun x : IdeleGroup₃ L => 1 + ‖inf (e1 x)‖ := continuous_const.add (RankinSelbergTheory.inf_cont.comp e1_cont).norm
  have c : Continuous fun x : IdeleGroup₃ L => (1 + ‖inf (e1 x)‖) ^ (-k) :=
    c0.rpow_const fun x => Or.inl (ne_of_gt (by have := norm_nonneg (inf (e1 x)); linarith))
  exact Measurable.ite ((RankinSelbergTheory.lev_open N).preimage e1_cont).measurableSet c.measurable measurable_const
theorem d_pos : (0 : ℝ) < dK L := by exact_mod_cast dK_pos
theorem ideleNorm_eq_exp (x : IdeleGroup₃ L) : abI x = Real.exp (dK L * lg x) := by
  have d : (dK L : ℝ) ≠ 0 := d_pos.ne'
  rw [lg, mul_div_cancel₀ _ d, Real.exp_log (ideleNorm_pos₂ x)]
theorem ab_rpow (σ : ℝ) (x : IdeleGroup₃ L) : abI x ^ σ = Real.exp (dK L * σ * lg x) := by
  rw [ideleNorm_eq_exp, ← Real.exp_mul]; congr 1; ring
theorem lin_D {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h) :
    ∫⁻ z in p1 ⁻¹' RankinSelbergTheory.D1 L, ENNReal.ofReal (h (lg z)) ∂νA L < ∞ := by
  have e : ∀ p : I1 L × ℝ, lg (spI p) = p.2 := fun p => congrArg Prod.snd (spI.left_inv p)
  have lm : Measurable (lg : IdeleGroup₃ L → ℝ) := RankinSelbergTheory.D.continuous_ideleLog.measurable
  rw [RankinSelbergTheory.D.restrict_ideleMeasure_eq_map_prod, lintegral_map (f := fun z => ENNReal.ofReal (h (lg z))) (hm.comp lm).ennreal_ofReal spI.measurable]
  simp only [e]
  rw [lintegral_prod (fun a : I1 L × ℝ => ENNReal.ofReal (h a.2)) (hm.comp measurable_snd).ennreal_ofReal.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [RankinSelbergTheory.q1.2.2.1, mul_one]
  exact hi.lintegral_lt_top
theorem w_tate {σ : ℝ} (hσ : 1 < σ) : ∃ k₀ : ℝ, ∀ k ≥ k₀, ∀ N : ℕ, 0 < N →
    ∫⁻ x : IdeleGroup₃ L, ENNReal.ofReal (w N k x * abI x ^ σ) ∂νA L < ∞ := by
  have d0 := d_pos (L := L)
  set d : ℝ := (dK L : ℝ) with hd
  have r1a : d < d * (1 + σ) / 2 := by nlinarith
  have r1b : d * (1 + σ) / 2 < d * σ := by nlinarith
  have r2a : d < d * σ + 1 := by nlinarith
  obtain ⟨c1, c10, h1⟩ := w_sum (L := L) r1a
  obtain ⟨c2, c20, h2⟩ := w_sum (L := L) r2a
  refine ⟨d * σ + 1, fun k hk N hN => ?_⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  set r1 := d * (1 + σ) / 2
  set r2 := d * σ + 1
  let h : ℝ → ℝ := fun τ => (Iic 0).indicator (fun τ => c1 * N ^ r1 * Real.exp ((d * σ - r1) * τ)) τ +
    (Ioi 0).indicator (fun τ => c2 * N ^ r2 * Real.exp ((d * σ - r2) * τ)) τ
  have hm : Measurable h := by
    refine Measurable.add (Measurable.indicator (by fun_prop) measurableSet_Iic) (Measurable.indicator (by fun_prop) measurableSet_Ioi)
  have hI : Integrable h := ((integrable_indicator_iff measurableSet_Iic).2 ((integrableOn_exp_mul_Iic (sub_pos.2 r1b) 0).const_mul _)).add
    ((integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_mul_Ioi (show d * σ - r2 < 0 by simp [r2]) 0).const_mul _))
  let f : IdeleGroup₃ L → ℂ := fun x => ((w N r2 x * abI x ^ σ : ℝ) : ℂ)
  have fm : Measurable f := Complex.measurable_ofReal.comp ((w_meas _ _).mul (continuous_ideleNorm₃.measurable.pow_const _))
  have en : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (w N r2 x * abI x ^ σ) := fun x => by
    have : 0 ≤ w N r2 x * abI x ^ σ := mul_nonneg (w_nonneg _ _ _) (Real.rpow_nonneg (ideleNorm_pos₂ x).le _)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg this]
  have bd : ∀ z : IdeleGroup₃ L, ∑' q : Lˣ, ‖f (principalIdele₂ L q * z)‖ₑ ≤ ENNReal.ofReal (h (lg z)) := fun z => by
    have a0 := Real.rpow_nonneg (ideleNorm_pos₂ z).le σ
    have e : ∀ q : Lˣ, w N r2 (principalIdele₂ L q * z) * abI (principalIdele₂ L q * z) ^ σ = w N r2 (principalIdele₂ L q * z) * abI z ^ σ := fun q => by
      rw [ideleNorm_mul₃, ideleNorm_principal_eq_one, one_mul]
    simp only [en, e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (w_nonneg _ _ _) a0) ((h2 N hN z).1.mul_right _), tsum_mul_right]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ab_rpow]
    rcases le_or_gt (lg z) 0 with p | p
    · have : h (lg z) = c1 * N ^ r1 * Real.exp ((d * σ - r1) * lg z) := by simp [h, p, not_lt.2 p]
      rw [this, sub_mul, sub_eq_add_neg, Real.exp_add, ← neg_mul, mul_comm (Real.exp _) (Real.exp _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine le_trans ?_ (h1 N hN z).2
      exact (h2 N hN z).1.tsum_le_tsum (fun q => w_anti (by simp [r1, r2]; nlinarith) _) (h1 N hN z).1
    · have : h (lg z) = c2 * N ^ r2 * Real.exp ((d * σ - r2) * lg z) := by simp [h, p, not_le.2 p]
      rw [this, sub_mul, sub_eq_add_neg, Real.exp_add, ← neg_mul, mul_comm (Real.exp _) (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h2 N hN z).2 (Real.exp_pos _).le
  have hi : ∫⁻ z in p1 ⁻¹' RankinSelbergTheory.D1 L, ∑' q, ‖f (principalIdele₂ L q * z)‖ₑ ∂νA L < ∞ :=
    lt_of_le_of_lt (lintegral_mono bd) (lin_D hm hI)
  have := (RankinSelbergTheory.D.unfolding_ideles_integral_tsum fm hi).1
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (this ▸ hi)
  rw [en]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (w_anti hk x) (Real.rpow_nonneg (ideleNorm_pos₂ x).le _))
theorem haar_c (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ m = c • νA L :=
  ⟨_, (Measure.haarScalarFactor_pos_of_isHaarMeasure m (νA L)).ne', Measure.isMulLeftInvariant_eq_smul m (νA L)⟩
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

theorem p_cont {X : Type*} [TopologicalSpace X] {f g : X → IdeleGroup₃ L} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => (![ideleToAdele (f t), ideleToAdele (g t)] : V2 L) :=
  continuous_pi fun i => by
    fin_cases i
    · exact LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp hf
    · exact LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp hg
theorem wt_two {N : ℕ} {k : ℝ} (k0 : 0 ≤ k) (x y : IdeleGroup₃ L) : wt N (2 * k) (![ideleToAdele x, ideleToAdele y] : V2 L) ≤ w N k x * w N k y := by
  by_cases h : Lev N (![ideleToAdele x, ideleToAdele y] : V2 L)
  · have hx : Lev N (e1 x) := fun _ => h 0
    have hy : Lev N (e1 y) := fun _ => h 1
    have nx : ‖inf (e1 x)‖ ≤ ‖inf (![ideleToAdele x, ideleToAdele y] : V2 L)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ =>
      norm_le_pi_norm (inf (![ideleToAdele x, ideleToAdele y] : V2 L)) 0
    have ny : ‖inf (e1 y)‖ ≤ ‖inf (![ideleToAdele x, ideleToAdele y] : V2 L)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ =>
      norm_le_pi_norm (inf (![ideleToAdele x, ideleToAdele y] : V2 L)) 1
    simp only [w, wt, if_pos h, if_pos hx, if_pos hy]
    have p : 0 < 1 + ‖inf (![ideleToAdele x, ideleToAdele y] : V2 L)‖ := by positivity
    have px : 0 < 1 + ‖inf (e1 x)‖ := by positivity
    have py : 0 < 1 + ‖inf (e1 y)‖ := by positivity
    rw [show -(2 * k) = -k + -k by ring, Real.rpow_add p]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos px (by linarith) (neg_nonpos.2 k0))
      (Real.rpow_le_rpow_of_nonpos py (by linarith) (neg_nonpos.2 k0)) (by positivity) (by positivity)
  · simp only [wt, if_neg h]; exact mul_nonneg (w_nonneg _ _ _) (w_nonneg _ _ _)
theorem phi_bd {N : ℕ} {k A : ℝ} {Φ : V2 L → ℂ} (k0 : 0 ≤ k) (h : Bd N (2 * k) A Φ) (x y : IdeleGroup₃ L) :
    ‖Φ ![ideleToAdele x, ideleToAdele y]‖ ≤ A * (w N k x * w N k y) :=
  (RankinSelbergTheory.Bd.le h _).trans (mul_le_mul_of_nonneg_left (wt_two k0 x y) (RankinSelbergTheory.Bd.nonneg h))
theorem w_tr {Q : Set (IdeleGroup₃ L)} (hQ : IsCompact Q) : ∃ (B : ℝ) (M : ℕ), 1 ≤ B ∧ 0 < M ∧ ∀ q ∈ Q, ∀ (y : IdeleGroup₃ L) (N : ℕ) (k : ℝ), 0 ≤ k →
    w N k (y * q) ≤ B ^ k * w (N * M) k y := by
  obtain ⟨A, M, A1, M0, h⟩ := RankinSelbergTheory.bd_tr (hQ.image (continuous_adelicScalar (ι := Fin 1))) (isCompact_singleton (x := (0 : AdelicRowVector L (Fin 1))))
  refine ⟨A, M, A1, M0, fun q hq y N k k0 => ?_⟩
  have := RankinSelbergTheory.Bd.le (h _ ⟨q, hq, rfl⟩ 0 rfl N k 1 _ k0 (RankinSelbergTheory.bd_wt N k)) (e1 y)
  have e : RankinSelbergTheory.act (e1 y) (AutomorphicRepresentationsGL.scA q) = e1 (y * q) := by rw [RankinSelbergTheory.act_scalarIdele]; funext i; simp [e1, mul_comm, map_mul]
  simp only [zero_add, e, Complex.norm_real, one_mul] at this
  rwa [Real.norm_of_nonneg (RankinSelbergTheory.wt_nonneg _ _ _)] at this
theorem haar_reg (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] : m.Regular := by
  have h := Measure.isMulLeftInvariant_eq_smul m (Measure.haar : Measure (IdeleGroup₃ L))
  rw [h]; infer_instance
theorem haar_inv (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] : m.IsInvInvariant := by
  have := haar_reg m
  infer_instance
theorem w_tate_m (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {σ : ℝ} (hσ : 1 < σ) : ∃ k₀ : ℝ, ∀ k ≥ k₀, ∀ N : ℕ, 0 < N →
    ∫⁻ x : IdeleGroup₃ L, ENNReal.ofReal (w N k x * abI x ^ σ) ∂m < ∞ := by
  obtain ⟨k₀, h⟩ := w_tate (L := L) hσ
  obtain ⟨c, -, hc⟩ := haar_c m
  refine ⟨k₀, fun k hk N hN => ?_⟩
  rw [hc, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (h k hk N hN)
def InnerWeightIntegral (m : Measure (IdeleGroup₃ L)) (N' N : ℕ) (k : ℝ) (x : IdeleGroup₃ L) : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (w N' k (x * t) * w N k t⁻¹) ∂m
theorem measurable_weight_mul_weight (N' N : ℕ) (k : ℝ) (x : IdeleGroup₃ L) : Measurable fun t : IdeleGroup₃ L => ENNReal.ofReal (w N' k (x * t) * w N k t⁻¹) :=
  (((w_meas N' k).comp (measurable_const_mul x)).mul ((w_meas N k).comp measurable_inv)).ennreal_ofReal
theorem core (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] : ∃ k₂ : ℝ, 0 ≤ k₂ ∧ ∀ k ≥ k₂, ∀ N' N : ℕ, 0 < N' → 0 < N → ∃ c ≥ (0 : ℝ), ∀ x : IdeleGroup₃ L,
    ∑' a : Lˣ, InnerWeightIntegral m N' N k (principalIdele₂ L a * x) ≤ ENNReal.ofReal (c * abI x ^ (-2 : ℝ)) := by
  have := haar_inv m
  obtain ⟨k₀, hk₀⟩ := w_tate_m m (L := L) (σ := 2) one_lt_two
  have d0 := d_pos (L := L)
  obtain ⟨c₁, c₁0, h₁⟩ := w_sum (L := L) (r := 2 * dK L) (by linarith)
  refine ⟨max (max k₀ (2 * dK L)) 0, le_max_right _ _, fun k hk N' N hN' hN => ?_⟩
  have k1 : k₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have k2 : 2 * (dK L : ℝ) ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have T := hk₀ k k1 N hN
  set I := ∫⁻ x : IdeleGroup₃ L, ENNReal.ofReal (w N k x * abI x ^ (2 : ℝ)) ∂m with hI
  set c' := c₁ * (N' : ℝ) ^ (2 * (dK L : ℝ)) with hc'
  have c'0 : 0 ≤ c' := by positivity
  refine ⟨c' * I.toReal, by positivity, fun x => ?_⟩
  simp only [InnerWeightIntegral]
  rw [← lintegral_tsum fun a => (measurable_weight_mul_weight N' N k _).aemeasurable]
  have pt : ∀ t : IdeleGroup₃ L, ∑' a : Lˣ, ENNReal.ofReal (w N' k (principalIdele₂ L a * x * t) * w N k t⁻¹) ≤
      ENNReal.ofReal (c' * abI x ^ (-2 : ℝ)) * ENNReal.ofReal (w N k t⁻¹ * abI t⁻¹ ^ (2 : ℝ)) := fun t => by
    have b0 := w_nonneg N k t⁻¹
    obtain ⟨s, b⟩ := h₁ N' hN' (x * t)
    have s' : Summable fun a : Lˣ => w N' k (principalIdele₂ L a * (x * t)) :=
      Summable.of_nonneg_of_le (fun _ => w_nonneg _ _ _) (fun a => w_anti k2 _) s
    have l : ∑' a : Lˣ, w N' k (principalIdele₂ L a * (x * t)) ≤ c' * abI (x * t) ^ (-2 : ℝ) := by
      refine (s'.tsum_le_tsum (fun a => w_anti k2 _) s).trans (b.trans_eq ?_)
      rw [ab_rpow, hc']; congr 2; ring
    simp only [mul_assoc (principalIdele₂ L _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (w_nonneg _ _ _) b0) (s'.mul_right _), tsum_mul_right,
      ← ENNReal.ofReal_mul (mul_nonneg c'0 (Real.rpow_nonneg (ideleNorm_pos₂ x).le _))]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right l b0).trans_eq ?_)
    have p1 := ideleNorm_pos₂ x
    have p2 := ideleNorm_pos₂ t
    rw [ideleNorm_mul₃, ideleNorm_inv, Real.mul_rpow p1.le p2.le, Real.inv_rpow p2.le, Real.rpow_neg p2.le]
    ring
  have gm : Measurable fun t : IdeleGroup₃ L => ENNReal.ofReal (w N k t * abI t ^ (2 : ℝ)) :=
    ((w_meas N k).mul (continuous_ideleNorm₃.measurable.pow_const _)).ennreal_ofReal
  calc _ ≤ ∫⁻ t, ENNReal.ofReal (c' * abI x ^ (-2 : ℝ)) * ENNReal.ofReal (w N k t⁻¹ * abI t⁻¹ ^ (2 : ℝ)) ∂m := lintegral_mono pt
    _ = ENNReal.ofReal (c' * abI x ^ (-2 : ℝ)) * I := by
      rw [lintegral_const_mul (f := fun t : IdeleGroup₃ L => ENNReal.ofReal (w N k t⁻¹ * abI t⁻¹ ^ (2 : ℝ))) _ (gm.comp measurable_inv), hI]
      congr 1
      exact (Measure.measurePreserving_inv m).lintegral_comp gm
    _ = _ := by
      have ab0 := mul_nonneg c'0 (Real.rpow_nonneg (ideleNorm_pos₂ x).le (-2 : ℝ))
      have : ENNReal.ofReal (c' * I.toReal * abI x ^ (-2 : ℝ)) = ENNReal.ofReal (c' * abI x ^ (-2 : ℝ)) * ENNReal.ofReal I.toReal := by
        rw [← ENNReal.ofReal_mul ab0]; congr 1; ring
      rw [this, ENNReal.ofReal_toReal T.ne]
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

variable {m : Measure (IdeleGroup₃ L)} {C : UnitaryIdeleCharacterPair L} {N N' : ℕ} {k A : ℝ} {Φ : V2 L → ℂ} {x : IdeleGroup₃ L}
theorem wf_le (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Φ : V2 L → ℂ) (x : IdeleGroup₃ L) :
    ‖VoronoiWhittakerFunction C m Φ x‖ ≤ √(abI x) * ∫ t, ‖Φ ![ideleToAdele (x * t), ideleToAdele t⁻¹]‖ ∂m := by
  unfold VoronoiWhittakerFunction
  rw [norm_mul, norm_mul, C.u₁, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (Real.sqrt_nonneg _)
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp [C.u₁, C.u₂]
theorem integral_weight_mul_weight (h : InnerWeightIntegral m N' N k x < ∞) : Integrable (fun t => w N' k (x * t) * w N k t⁻¹) m ∧
    ∫ t, w N' k (x * t) * w N k t⁻¹ ∂m = (InnerWeightIntegral m N' N k x).toReal := by
  have mm : Measurable fun t : IdeleGroup₃ L => w N' k (x * t) * w N k t⁻¹ :=
    ((w_meas N' k).comp (measurable_const_mul x)).mul ((w_meas N k).comp measurable_inv)
  have p : 0 ≤ᵐ[m] fun t : IdeleGroup₃ L => w N' k (x * t) * w N k t⁻¹ := .of_forall fun t => mul_nonneg (w_nonneg _ _ _) (w_nonneg _ _ _)
  exact ⟨⟨mm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal p).2 h⟩, integral_eq_lintegral_of_nonneg_ae p mm.aestronglyMeasurable⟩
theorem phi_int (k0 : 0 ≤ k) (hc : Continuous Φ) (hB : Bd N (2 * k) A Φ) (x : IdeleGroup₃ L) (h : InnerWeightIntegral m N N k x < ∞) :
    Integrable (fun t => Φ ![ideleToAdele (x * t), ideleToAdele t⁻¹]) m ∧ ∫ t, ‖Φ ![ideleToAdele (x * t), ideleToAdele t⁻¹]‖ ∂m ≤ A * (InnerWeightIntegral m N N k x).toReal := by
  obtain ⟨i, e⟩ := integral_weight_mul_weight h
  have c : Continuous fun t : IdeleGroup₃ L => Φ ![ideleToAdele (x * t), ideleToAdele t⁻¹] := hc.comp (p_cont (continuous_const.mul continuous_id) continuous_inv)
  have b : ∀ t, ‖Φ ![ideleToAdele (x * t), ideleToAdele t⁻¹]‖ ≤ A * (w N k (x * t) * w N k t⁻¹) := fun t => phi_bd k0 hB _ _
  have I : Integrable (fun t => Φ ![ideleToAdele (x * t), ideleToAdele t⁻¹]) m := (i.const_mul A).mono' c.aestronglyMeasurable (.of_forall b)
  refine ⟨I, ?_⟩
  rw [← e, ← integral_const_mul]
  exact integral_mono I.norm (i.const_mul A) b
theorem wf_bd (k0 : 0 ≤ k) (hc : Continuous Φ) (hB : Bd N (2 * k) A Φ) (x : IdeleGroup₃ L) (h : InnerWeightIntegral m N N k x < ∞) :
    ‖VoronoiWhittakerFunction C m Φ x‖ ≤ √(abI x) * (A * (InnerWeightIntegral m N N k x).toReal) :=
  (wf_le C m Φ x).trans (mul_le_mul_of_nonneg_left (phi_int k0 hc hB x h).2 (Real.sqrt_nonneg _))
theorem wf_cont (k0 : 0 ≤ k) (hc : Continuous Φ) (hB : Bd N (2 * k) A Φ) (hN : 0 < N)
    (hf : ∀ N' : ℕ, 0 < N' → ∀ x : IdeleGroup₃ L, InnerWeightIntegral m N' N k x < ∞) : Continuous (VoronoiWhittakerFunction C m Φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨Q, cq, qn⟩ := exists_compact_mem_nhds (1 : IdeleGroup₃ L)
  obtain ⟨B, M, B1, M0, hq⟩ := w_tr cq
  have U : ∀ᶠ x in 𝓝 x₀, x₀⁻¹ * x ∈ Q := by
    have cc : Continuous fun x : IdeleGroup₃ L => x₀⁻¹ * x := continuous_const.mul continuous_id
    have : Tendsto (fun x => x₀⁻¹ * x) (𝓝 x₀) (𝓝 1) := by simpa using cc.tendsto x₀
    exact this qn
  have A0 := RankinSelbergTheory.Bd.nonneg hB
  obtain ⟨i, -⟩ := integral_weight_mul_weight (hf (N * M) (by positivity) x₀)
  have hd : ContinuousAt (fun x => ∫ t, Φ ![ideleToAdele (x * t), ideleToAdele t⁻¹] * (C.χ₁ t / C.χ₂ t : ℂ) ∂m) x₀ := by
    refine continuousAt_of_dominated (bound := fun t => A * (B ^ k * (w (N * M) k (x₀ * t) * w N k t⁻¹))) (.of_forall fun x => ?_) ?_
      ((i.const_mul _).const_mul _) (.of_forall fun t => ?_)
    · exact ((hc.comp (p_cont (continuous_const.mul continuous_id) continuous_inv)).mul
        ((Units.continuous_val.comp C.c₁).div (Units.continuous_val.comp C.c₂) fun t => Units.ne_zero _)).aestronglyMeasurable
    · filter_upwards [U] with x hx
      refine .of_forall fun t => ?_
      rw [norm_mul, show ‖(C.χ₁ t / C.χ₂ t : ℂ)‖ = 1 by simp [C.u₁, C.u₂], mul_one]
      refine (phi_bd k0 hB _ _).trans (mul_le_mul_of_nonneg_left ?_ A0)
      have e : x * t = x₀ * t * (x₀⁻¹ * x) := by rw [mul_comm x₀ t, mul_assoc, mul_inv_cancel_left, mul_comm]
      rw [e, ← mul_assoc (B ^ k)]
      exact mul_le_mul_of_nonneg_right (hq _ hx _ _ _ k0) (w_nonneg _ _ _)
    · exact (((hc.comp (p_cont (continuous_id.mul continuous_const) continuous_const)).mul continuous_const)).continuousAt
  unfold VoronoiWhittakerFunction
  exact (((Units.continuous_val.comp C.c₁).continuousAt).mul
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_ideleNorm₃)).continuousAt).mul hd
theorem shift {G : Type*} [CommGroup G] (a x₀ x t : G) : a * x * t = a * x₀ * t * (x₀⁻¹ * x) := by
  have : x₀ * x₀⁻¹ = 1 := mul_inv_cancel x₀
  calc a * x * t = a * (x₀ * x₀⁻¹) * x * t := by rw [this, mul_one]
    _ = _ := by ac_rfl
theorem sum_cont (k0 : 0 ≤ k) (hc : Continuous Φ) (hB : Bd N (2 * k) A Φ) (hN : 0 < N)
    (hf : ∀ N' : ℕ, 0 < N' → ∀ x : IdeleGroup₃ L, ∑' a : Lˣ, InnerWeightIntegral m N' N k (principalIdele₂ L a * x) ≠ ∞) :
    Continuous fun x => ∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * x) := by
  have hf1 : ∀ N' : ℕ, 0 < N' → ∀ x : IdeleGroup₃ L, InnerWeightIntegral m N' N k x < ∞ := fun N' h x => by
    have := ENNReal.le_tsum (f := fun a : Lˣ => InnerWeightIntegral m N' N k (principalIdele₂ L a * x)) 1
    simp only [map_one, one_mul] at this
    exact lt_of_le_of_lt this (hf N' h x).lt_top
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨Q, cq, qn⟩ := exists_compact_mem_nhds (1 : IdeleGroup₃ L)
  obtain ⟨B, M, B1, M0, hq⟩ := w_tr cq
  obtain ⟨R, hR⟩ := cq.bddAbove_image (Real.continuous_sqrt.comp continuous_ideleNorm₃).continuousOn
  have cc : Continuous fun x : IdeleGroup₃ L => x₀⁻¹ * x := continuous_const.mul continuous_id
  have U : {x | x₀⁻¹ * x ∈ Q} ∈ 𝓝 x₀ := by
    have : Tendsto (fun x => x₀⁻¹ * x) (𝓝 x₀) (𝓝 1) := by simpa using cc.tendsto x₀
    exact this qn
  have A0 := RankinSelbergTheory.Bd.nonneg hB
  have B0 : 0 ≤ B ^ k := Real.rpow_nonneg (by linarith) _
  have s0 := Real.sqrt_nonneg (abI x₀)
  have us : Summable fun a : Lˣ => √(abI x₀) * |R| * (A * (B ^ k * (InnerWeightIntegral m (N * M) N k (principalIdele₂ L a * x₀)).toReal)) :=
    (((ENNReal.summable_toReal (hf _ (by positivity) x₀)).mul_left _).mul_left _).mul_left _
  have ca : ∀ a : Lˣ, Continuous fun x : IdeleGroup₃ L => principalIdele₂ L a * x := fun a => continuous_const.mul continuous_id
  refine (continuousOn_tsum (fun a => ((wf_cont k0 hc hB hN hf1).comp (ca a)).continuousOn) us
    fun a x hx => ?_).continuousAt U
  show ‖VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * x)‖ ≤ _
  refine (wf_bd k0 hc hB _ (hf1 N hN _)).trans ?_
  have r0 : √(abI (x₀⁻¹ * x)) ≤ |R| := (hR ⟨_, hx, rfl⟩).trans (le_abs_self R)
  have e : abI (principalIdele₂ L a * x) = abI x₀ * abI (x₀⁻¹ * x) := by
    rw [ideleNorm_mul₃, ideleNorm_principal_eq_one, one_mul, ideleNorm_mul₃, ideleNorm_inv, mul_inv_cancel_left₀ (ideleNorm_pos₂ _).ne']
  have l : InnerWeightIntegral m N N k (principalIdele₂ L a * x) ≤ ENNReal.ofReal (B ^ k) * InnerWeightIntegral m (N * M) N k (principalIdele₂ L a * x₀) := by
    simp only [InnerWeightIntegral]
    rw [← lintegral_const_mul _ (measurable_weight_mul_weight _ _ _ _)]
    refine lintegral_mono fun t => ?_
    rw [← ENNReal.ofReal_mul B0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [shift (principalIdele₂ L a) x₀ x t, ← mul_assoc (B ^ k)]
    exact mul_le_mul_of_nonneg_right (hq (x₀⁻¹ * x) hx (principalIdele₂ L a * x₀ * t) N k k0) (w_nonneg N k t⁻¹)
  have l' : (InnerWeightIntegral m N N k (principalIdele₂ L a * x)).toReal ≤ B ^ k * (InnerWeightIntegral m (N * M) N k (principalIdele₂ L a * x₀)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf1 (N * M) (by positivity) (principalIdele₂ L a * x₀)).ne) l
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal B0] at this
  rw [e, Real.sqrt_mul (ideleNorm_pos₂ _).le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left r0 s0) (mul_le_mul_of_nonneg_left l' A0) (by positivity) (by positivity)
theorem integral_norm_mul_ideleNorm_rpow_le (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {σ : ℝ} {N : ℕ} (k0 : 0 ≤ k) (hc : Continuous Φ) (hB : Bd N (2 * k) A Φ)
    (h : ∫⁻ x : IdeleGroup₃ L, ENNReal.ofReal (w N k x * abI x ^ σ) ∂m < ∞) :
    Integrable (fun x : IdeleGroup₃ L × IdeleGroup₃ L => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ) (m.prod m) ∧
    ∫ x : IdeleGroup₃ L × IdeleGroup₃ L, ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ ∂m.prod m ≤
      (∫ x, w N k x * abI x ^ σ ∂m) * (∫ x, w N k x * abI x ^ σ ∂m) * A := by
  have ab : ∀ x : IdeleGroup₃ L, 0 ≤ abI x ^ σ := fun x => Real.rpow_nonneg (ideleNorm_pos₂ x).le _
  have fm : Measurable fun x : IdeleGroup₃ L => w N k x * abI x ^ σ := (w_meas N k).mul (continuous_ideleNorm₃.measurable.pow_const _)
  have p : 0 ≤ᵐ[m] fun x : IdeleGroup₃ L => w N k x * abI x ^ σ := .of_forall fun x => mul_nonneg (w_nonneg _ _ _) (ab x)
  have fi : Integrable (fun x : IdeleGroup₃ L => w N k x * abI x ^ σ) m := ⟨fm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal p).2 h⟩
  have pi := (fi.mul_prod fi).const_mul A
  have b : ∀ x : IdeleGroup₃ L × IdeleGroup₃ L, ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ ≤ A * ((w N k x.1 * abI x.1 ^ σ) * (w N k x.2 * abI x.2 ^ σ)) := fun x => by
    rw [ideleNorm_mul₃, Real.mul_rpow (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le]
    calc _ ≤ A * (w N k x.1 * w N k x.2) * (abI x.1 ^ σ * abI x.2 ^ σ) :=
          mul_le_mul_of_nonneg_right (phi_bd k0 hB _ _) (mul_nonneg (ab _) (ab _))
      _ = _ := by ring
  have nn : ∀ x : IdeleGroup₃ L × IdeleGroup₃ L, 0 ≤ ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ := fun x => mul_nonneg (norm_nonneg _) (ab _)
  have cm : Continuous fun x : IdeleGroup₃ L × IdeleGroup₃ L => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ :=
    (hc.comp (p_cont continuous_fst continuous_snd)).norm.mul
      ((continuous_ideleNorm₃.comp (continuous_fst.mul continuous_snd)).rpow_const fun x => Or.inl (ideleNorm_pos₂ _).ne')
  have I : Integrable (fun x : IdeleGroup₃ L × IdeleGroup₃ L => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ) (m.prod m) :=
    pi.mono' cm.aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_of_nonneg (nn x)]; exact b x)
  refine ⟨I, (integral_mono I pi b).trans_eq ?_⟩
  rw [integral_const_mul, integral_prod_mul (fun x : IdeleGroup₃ L => w N k x * abI x ^ σ) (fun x : IdeleGroup₃ L => w N k x * abI x ^ σ)]
  ring
theorem wS' : CyclicBaseChange.E.VoronoiSumProperties := fun L _ _ C m N hm hN σ hσ => by
  obtain ⟨k₂, k20, hc⟩ := core m
  obtain ⟨k₁, h₁⟩ := w_tate_m m hσ
  have k0 : 0 ≤ max k₂ k₁ := k20.trans (le_max_left _ _)
  set k := max k₂ k₁ with hk
  refine ⟨2 * k, (∫ x, w N k x * abI x ^ σ ∂m) * (∫ x, w N k x * abI x ^ σ ∂m), fun Φ A hΦ hB => ?_⟩
  have hf : ∀ N' : ℕ, 0 < N' → ∀ x : IdeleGroup₃ L, ∑' a : Lˣ, InnerWeightIntegral m N' N k (principalIdele₂ L a * x) ≠ ∞ := fun N' h x => by
    obtain ⟨c, -, b⟩ := hc k (le_max_left _ _) N' N h hN
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b x)
  have hf1 : ∀ N' : ℕ, 0 < N' → ∀ x : IdeleGroup₃ L, InnerWeightIntegral m N' N k x < ∞ := fun N' h x => by
    have := ENNReal.le_tsum (f := fun a : Lˣ => InnerWeightIntegral m N' N k (principalIdele₂ L a * x)) 1
    simp only [map_one, one_mul] at this
    exact lt_of_le_of_lt this (hf N' h x).lt_top
  have A0 := RankinSelbergTheory.Bd.nonneg hB
  obtain ⟨i4, b4⟩ := integral_norm_mul_ideleNorm_rpow_le m k0 hΦ hB (h₁ k (le_max_right _ _) N hN)
  refine ⟨fun a => (phi_int k0 hΦ hB a (hf1 N hN a)).1, fun t => ?_, sum_cont k0 hΦ hB hN hf, i4, b4⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
    (((ENNReal.summable_toReal (hf N hN t)).mul_left A).mul_left √(abI t))
  have := wf_bd (C := C) (m := m) k0 hΦ hB (principalIdele₂ L a * t) (hf1 N hN _)
  rwa [ideleNorm_mul₃, ideleNorm_principal_eq_one, one_mul] at this
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

open Complex (exp) 
theorem hi_of {F : IdeleGroup₃ L → ℂ} (hm : Measurable F) (hF : Integrable F (νA L)) :
    ∫⁻ z in p1 ⁻¹' RankinSelbergTheory.D1 L, ∑' q : Lˣ, ‖F (principalIdele₂ L q * z)‖ₑ ∂νA L < ∞ := by
  have e := (RankinSelbergTheory.D.fdI (K := L)).lintegral_eq_tsum'' (fun x => ‖F x‖ₑ)
  have e2 : ∑' g : (principalIdele₂ L).range, ∫⁻ x in p1 ⁻¹' RankinSelbergTheory.D1 L, ‖F (g • x)‖ₑ ∂νA L =
      ∑' q : Lˣ, ∫⁻ x in p1 ⁻¹' RankinSelbergTheory.D1 L, ‖F (principalIdele₂ L q * x)‖ₑ ∂νA L :=
    ((Equiv.ofInjective (principalIdele₂ L) RankinSelbergTheory.D.rationalIdele_injective).tsum_eq (fun g : (principalIdele₂ L).range => ∫⁻ x in p1 ⁻¹' RankinSelbergTheory.D1 L, ‖F (g • x)‖ₑ ∂νA L)).symm
  rw [lintegral_tsum (f := fun (q : Lˣ) z => ‖F (principalIdele₂ L q * z)‖ₑ) fun q => (hm.comp (measurable_const_mul _)).enorm.aemeasurable, ← e2, ← e]
  exact hF.2
theorem integral_weight_mul_eq_of_integrable {W₁ W₂ c h h' : IdeleGroup₃ L → ℂ} (m₁ : Measurable W₁) (m₂ : Measurable W₂) (mh : Measurable h) (mh' : Measurable h')
    (hc : ∀ (q : Lˣ) z, c (principalIdele₂ L q * z) = c z) (hh : ∀ (q : Lˣ) z, h (principalIdele₂ L q * z) = h z) (hh' : ∀ x, h' x⁻¹ = c x * h x)
    (eq : ∀ z, ∑' q : Lˣ, W₁ (principalIdele₂ L q * z) = c z * ∑' q : Lˣ, W₂ (principalIdele₂ L q * z⁻¹))
    (i₁ : Integrable (fun x => W₁ x * h x) (νA L)) (i₂ : Integrable (fun x => W₂ x * h' x) (νA L)) :
    ∫ x, W₁ x * h x ∂νA L = ∫ x, W₂ x * h' x ∂νA L := by
  have := haar_inv (νA L)
  have mF₁ : Measurable fun x : IdeleGroup₃ L => W₁ x * h x := m₁.mul mh
  have u₁ := (RankinSelbergTheory.D.unfolding_ideles_integral_tsum mF₁ (hi_of mF₁ i₁)).2.2
  have mF : Measurable fun x : IdeleGroup₃ L => W₂ x⁻¹ * h' x⁻¹ := (m₂.comp measurable_inv).mul (mh'.comp measurable_inv)
  have i₂' : Integrable (fun x : IdeleGroup₃ L => W₂ x⁻¹ * h' x⁻¹) (νA L) := i₂.comp_inv
  have u₂ := (RankinSelbergTheory.D.unfolding_ideles_integral_tsum mF (hi_of mF i₂')).2.2
  have e₂ : ∫ x, W₂ x * h' x ∂νA L = ∫ x, W₂ x⁻¹ * h' x⁻¹ ∂νA L := (integral_inv_eq_self (fun x => W₂ x * h' x) (νA L)).symm
  rw [e₂, u₁, u₂]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have a : ∀ q : Lˣ, W₁ (principalIdele₂ L q * z) * h (principalIdele₂ L q * z) = W₁ (principalIdele₂ L q * z) * h z := fun q => by rw [hh]
  have b : ∀ q : Lˣ, W₂ (principalIdele₂ L q * z)⁻¹ * h' (principalIdele₂ L q * z)⁻¹ = W₂ (principalIdele₂ L q⁻¹ * z⁻¹) * (c z * h z) := fun q => by
    rw [hh', hc, hh, mul_inv, map_inv]
  simp only [a, b]
  have t : ∑' x : Lˣ, W₂ (principalIdele₂ L x⁻¹ * z⁻¹) = ∑' q : Lˣ, W₂ (principalIdele₂ L q * z⁻¹) := (Equiv.inv Lˣ).tsum_eq (fun q : Lˣ => W₂ (principalIdele₂ L q * z⁻¹))
  rw [tsum_mul_right, tsum_mul_right, eq, t]
  ring
theorem ent {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} {l : X → ℝ} (ml : Measurable l)
    (hf : ∀ b : ℝ, Integrable (fun x => f x * Complex.exp (b * l x)) μ) :
    Differentiable ℂ fun s : ℂ => ∫ x, f x * Complex.exp (s * l x) ∂μ := by
  intro s₀
  have f0 : AEStronglyMeasurable f μ := by simpa using (hf 0).1
  have cm : ∀ s : ℂ, Measurable fun x => Complex.exp (s * l x) := fun s => by
    have := Complex.measurable_ofReal.comp ml
    exact Complex.measurable_exp.comp (measurable_const.mul this)
  set σ := s₀.re with hσ
  have hb : ∀ b : ℝ, Integrable (fun x => ‖f x‖ * Real.exp (b * l x)) μ := fun b => (hf b).norm.congr (.of_forall fun x => by
    simp only [norm_mul, Complex.norm_exp]; simp)
  have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℂ) (x₀ := s₀)
    (F := fun s x => f x * Complex.exp (s * l x)) (F' := fun s x => f x * (l x * Complex.exp (s * l x)))
    (bound := fun x => ‖f x‖ * Real.exp ((σ + 2) * l x) + ‖f x‖ * Real.exp ((σ - 2) * l x))
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun s => f0.mul (cm s).aestronglyMeasurable) ?_ ?_ ?_ ((hb _).add (hb _)) ?_
  · exact main.2.differentiableAt
  · refine (hb σ).mono' (f0.mul (cm s₀).aestronglyMeasurable) (.of_forall fun x => le_of_eq ?_)
    simp [Complex.norm_exp, hσ]
  · exact f0.mul ((Complex.measurable_ofReal.comp ml).mul (cm s₀)).aestronglyMeasurable
  · refine .of_forall fun x s hs => ?_
    have d : |s.re - σ| < 1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt (by simpa [dist_eq_norm] using hs) |>.trans_eq' (by simp [hσ])
    have d' := abs_lt.1 d
    simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have re : (s * (l x : ℂ)).re = s.re * l x := by simp
    rw [re, ← mul_add, ]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_or_gt 0 (l x) with p | p
    · have a : |l x| ≤ Real.exp (l x) := by rw [abs_of_nonneg p]; linarith [Real.add_one_le_exp (l x)]
      have b : Real.exp (s.re * l x) ≤ Real.exp ((σ + 1) * l x) := Real.exp_le_exp.2 (by nlinarith)
      have := mul_le_mul a b (Real.exp_pos _).le (Real.exp_pos _).le
      rw [← Real.exp_add] at this
      refine this.trans ?_
      rw [show l x + (σ + 1) * l x = (σ + 2) * l x by ring]
      linarith [Real.exp_pos ((σ - 2) * l x)]
    · have a : |l x| ≤ Real.exp (-l x) := by rw [abs_of_neg p]; linarith [Real.add_one_le_exp (-l x)]
      have b : Real.exp (s.re * l x) ≤ Real.exp ((σ - 1) * l x) := Real.exp_le_exp.2 (by nlinarith)
      have := mul_le_mul a b (Real.exp_pos _).le (Real.exp_pos _).le
      rw [← Real.exp_add] at this
      refine this.trans ?_
      rw [show -l x + (σ - 1) * l x = (σ - 2) * l x by ring]
      linarith [Real.exp_pos ((σ + 2) * l x)]
  · refine .of_forall fun x s hs => ?_
    have := ((hasDerivAt_id s).mul_const (l x : ℂ)).cexp.const_mul (f x)
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

variable {m : Measure (IdeleGroup₃ L)} {C : UnitaryIdeleCharacterPair L} {Φ : V2 L → ℂ}
def lw (x : IdeleGroup₃ L) : ℝ := Real.log (abI x)
theorem continuous_logWeight : Continuous (lw : IdeleGroup₃ L → ℝ) := continuous_ideleNorm₃.log fun x => (ideleNorm_pos₂ x).ne'
theorem logWeight_mul (x y : IdeleGroup₃ L) : lw (x * y) = lw x + lw y := by
  rw [lw, ideleNorm_mul₃, Real.log_mul (ideleNorm_pos₂ _).ne' (ideleNorm_pos₂ _).ne']; rfl
theorem logWeight_inv (x : IdeleGroup₃ L) : lw x⁻¹ = -lw x := by rw [lw, ideleNorm_inv, Real.log_inv]; rfl
theorem lw_ratI_eq_zero (a : Lˣ) : lw (principalIdele₂ L a) = 0 := by rw [lw, ideleNorm_principal_eq_one, Real.log_one]
theorem ab_exp (x : IdeleGroup₃ L) (s : ℂ) : (abI x : ℂ) ^ s = Complex.exp (s * lw x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (ideleNorm_pos₂ x).ne'), lw, Complex.ofReal_log (ideleNorm_pos₂ x).le, mul_comm]
theorem sq_exp (x : IdeleGroup₃ L) : ((√(abI x) : ℝ) : ℂ) = Complex.exp ((1 / 2 : ℂ) * lw x) := by
  rw [← ab_exp, Real.sqrt_eq_rpow, Complex.ofReal_cpow (ideleNorm_pos₂ x).le]; norm_num
theorem int_all (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [hm : m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun x : IdeleGroup₃ L × IdeleGroup₃ L => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ) (m.prod m) := by
  obtain ⟨hc, N, hN, hk⟩ := h
  obtain ⟨k, c, H⟩ := wS' L C m N hm hN σ hσ
  obtain ⟨A, hA⟩ := hk k
  exact (H Φ A hc hA).2.2.2.1
theorem continuous_voronoiWhittakerFunction (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [hm : m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) : Continuous (VoronoiWhittakerFunction C m Φ) := by
  obtain ⟨hc, N, hN, hk⟩ := h
  obtain ⟨k₂, k20, H⟩ := core m
  obtain ⟨A, hA⟩ := hk (2 * k₂)
  refine wf_cont k20 hc hA hN fun N' h x => ?_
  obtain ⟨c, -, b⟩ := H k₂ le_rfl N' N h hN
  have := ENNReal.le_tsum (f := fun a : Lˣ => InnerWeightIntegral m N' N k₂ (principalIdele₂ L a * x)) 1
  simp only [map_one, one_mul] at this
  exact lt_of_le_of_lt (this.trans (b x)) ENNReal.ofReal_lt_top
def T (p : IdeleGroup₃ L × IdeleGroup₃ L) : IdeleGroup₃ L × IdeleGroup₃ L := (p.2 * p.1, p.1⁻¹)
theorem mpT (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] : MeasurePreserving (T : IdeleGroup₃ L × IdeleGroup₃ L → _) (m.prod m) (m.prod m) :=
  measurePreserving_mul_prod_inv m m
theorem int_T (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {f : IdeleGroup₃ L × IdeleGroup₃ L → ℂ} (hf : AEStronglyMeasurable f (m.prod m)) :
    ∫ p, f (T p) ∂m.prod m = ∫ p, f p ∂m.prod m := by
  conv_rhs => rw [← (mpT m).map_eq]
  exact (integral_map (mpT m).aemeasurable (by rwa [(mpT m).map_eq])).symm
theorem int_Tr (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {f : IdeleGroup₃ L × IdeleGroup₃ L → ℝ} (hf : AEStronglyMeasurable f (m.prod m)) :
    ∫ p, f (T p) ∂m.prod m = ∫ p, f p ∂m.prod m := by
  conv_rhs => rw [← (mpT m).map_eq]
  exact (integral_map (mpT m).aemeasurable (by rwa [(mpT m).map_eq])).symm
def V (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Φ : V2 L → ℂ) (r : IdeleGroup₃ L) : ℂ := ∫ t, Φ ![ideleToAdele (r * t), ideleToAdele t⁻¹] * (C.χ₁ t / C.χ₂ t : ℂ) ∂m
theorem Wf_eq (r : IdeleGroup₃ L) : VoronoiWhittakerFunction C m Φ r = C.χ₁ r * (√(abI r) : ℝ) * V C m Φ r := rfl
theorem mu_cont : Continuous fun t : IdeleGroup₃ L => (C.χ₁ t / C.χ₂ t : ℂ) :=
  (Units.continuous_val.comp C.c₁).div (Units.continuous_val.comp C.c₂) fun t => Units.ne_zero _
theorem mu_norm (t : IdeleGroup₃ L) : ‖(C.χ₁ t / C.χ₂ t : ℂ)‖ = 1 := by simp [C.u₁, C.u₂]
def J (C : UnitaryIdeleCharacterPair L) (Φ : V2 L → ℂ) (p : IdeleGroup₃ L × IdeleGroup₃ L) : ℂ := Φ ![ideleToAdele (p.2 * p.1), ideleToAdele p.1⁻¹] * (C.χ₁ p.1 / C.χ₂ p.1 : ℂ)
theorem J_norm (p : IdeleGroup₃ L × IdeleGroup₃ L) : ‖J C Φ p‖ = ‖Φ ![ideleToAdele (p.2 * p.1), ideleToAdele p.1⁻¹]‖ := by rw [J, norm_mul, mu_norm, mul_one]
theorem J_cont (h : Continuous Φ) : Continuous (J C Φ) :=
  (h.comp (p_cont (continuous_snd.mul continuous_fst) continuous_fst.inv)).mul (mu_cont.comp continuous_fst)
def P (Φ : V2 L → ℂ) (σ : ℝ) (p : IdeleGroup₃ L × IdeleGroup₃ L) : ℝ := ‖Φ ![ideleToAdele (p.2 * p.1), ideleToAdele p.1⁻¹]‖ * abI p.2 ^ σ
theorem P_eq (σ : ℝ) (p : IdeleGroup₃ L × IdeleGroup₃ L) : P Φ σ p = (fun x : IdeleGroup₃ L × IdeleGroup₃ L => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ) (T p) := by
  simp [P, T, mul_assoc]
theorem Q_cont (σ : ℝ) (h : Continuous Φ) : Continuous fun x : IdeleGroup₃ L × IdeleGroup₃ L => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ :=
  (h.comp (p_cont continuous_fst continuous_snd)).norm.mul
    ((continuous_ideleNorm₃.comp (continuous_fst.mul continuous_snd)).rpow_const fun x => Or.inl (ideleNorm_pos₂ _).ne')
theorem int_P (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {σ : ℝ} (hσ : 1 < σ) : Integrable (P Φ σ) (m.prod m) := by
  have := ((mpT m).integrable_comp (Q_cont σ h.1).aestronglyMeasurable).2 (int_all C m h hσ)
  exact this.congr (.of_forall fun p => (P_eq σ p).symm)
theorem int_J (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {σ : ℝ} (hσ : 1 < σ) {G : IdeleGroup₃ L → ℂ} (hG : Measurable G)
    (b : ∀ r, ‖G r‖ ≤ abI r ^ σ) : Integrable (fun p : IdeleGroup₃ L × IdeleGroup₃ L => J C Φ p * G p.2) (m.prod m) :=
  (int_P C m h hσ).mono' ((J_cont h.1).aestronglyMeasurable.mul (hG.comp measurable_snd).aestronglyMeasurable) (.of_forall fun p => by
    rw [norm_mul, J_norm, P]; exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
theorem int_V (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {σ : ℝ} (hσ : 1 < σ) {G : IdeleGroup₃ L → ℂ} (hG : Measurable G)
    (b : ∀ r, ‖G r‖ ≤ abI r ^ σ) : Integrable (fun r => V C m Φ r * G r) m := by
  refine (int_J (C := C) m h hσ hG b).integral_prod_right.congr (.of_forall fun r => ?_)
  simp only [V, J]
  exact integral_mul_const _ _
theorem measurable_firstCharacter : Measurable fun r : IdeleGroup₃ L => (C.χ₁ r : ℂ) := (Units.continuous_val.comp C.c₁).measurable
theorem G_of {σ : ℝ} {g : IdeleGroup₃ L → ℂ} (b : ∀ r, ‖g r‖ ≤ abI r ^ (σ - 1 / 2)) (r : IdeleGroup₃ L) :
    ‖(C.χ₁ r : ℂ) * ((√(abI r) : ℝ) : ℂ) * g r‖ ≤ abI r ^ σ := by
  rw [norm_mul, norm_mul, C.u₁, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
  calc _ ≤ abI r ^ (1 / 2 : ℝ) * abI r ^ (σ - 1 / 2) := mul_le_mul_of_nonneg_left (b r) (Real.rpow_nonneg (ideleNorm_pos₂ r).le _)
    _ = _ := by rw [← Real.rpow_add (ideleNorm_pos₂ r)]; congr 1; ring
theorem G_m {g : IdeleGroup₃ L → ℂ} (hg : Measurable g) : Measurable fun r : IdeleGroup₃ L => (C.χ₁ r : ℂ) * ((√(abI r) : ℝ) : ℂ) * g r :=
  (measurable_firstCharacter.mul (Complex.measurable_ofReal.comp (Real.continuous_sqrt.comp continuous_ideleNorm₃).measurable)).mul hg
theorem W_V (g : IdeleGroup₃ L → ℂ) (r : IdeleGroup₃ L) : VoronoiWhittakerFunction C m Φ r * g r = V C m Φ r * ((C.χ₁ r : ℂ) * ((√(abI r) : ℝ) : ℂ) * g r) := by
  rw [Wf_eq]; ring
theorem int_W (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {σ : ℝ} (hσ : 1 < σ) {g : IdeleGroup₃ L → ℂ} (hg : Measurable g)
    (b : ∀ r, ‖g r‖ ≤ abI r ^ (σ - 1 / 2)) : Integrable (fun r => VoronoiWhittakerFunction C m Φ r * g r) m :=
  (int_V (C := C) m h hσ (G_m hg) (G_of b)).congr (.of_forall fun r => (W_V g r).symm)
theorem W_norm (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {σ : ℝ} (hσ : 1 < σ) {g : IdeleGroup₃ L → ℂ} (hg : Measurable g)
    (b : ∀ r, ‖g r‖ ≤ abI r ^ (σ - 1 / 2)) :
    ∫ r, ‖VoronoiWhittakerFunction C m Φ r * g r‖ ∂m ≤ ∫ x : IdeleGroup₃ L × IdeleGroup₃ L, ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ ∂m.prod m := by
  have ip := int_P C m h hσ
  have e : ∫ x : IdeleGroup₃ L × IdeleGroup₃ L, ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ ∂m.prod m = ∫ r, ∫ t, P Φ σ (t, r) ∂m ∂m := by
    rw [← integral_prod_symm _ ip, ← int_Tr m (Q_cont σ h.1).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun p => (P_eq σ p).symm)
  rw [e]
  refine integral_mono (int_W m h hσ hg b).norm ip.integral_prod_right fun r => ?_
  simp only [W_V g r, norm_mul]
  have ab : 0 ≤ abI r ^ σ := Real.rpow_nonneg (ideleNorm_pos₂ r).le _
  have e2 : ∫ t, P Φ σ (t, r) ∂m = (∫ t, ‖J C Φ (t, r)‖ ∂m) * abI r ^ σ := by
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t => by simp only [P, J_norm])
  have := G_of (C := C) b r
  rw [norm_mul, norm_mul] at this
  rw [e2]
  exact mul_le_mul (norm_integral_le_integral_norm _) this (by positivity) (by positivity)
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

variable {m : Measure (IdeleGroup₃ L)} {C : UnitaryIdeleCharacterPair L} {Φ : V2 L → ℂ}
theorem zr (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {α β : IdeleGroup₃ L →* ℂˣ} (ca : Continuous α) (cb : Continuous β)
    (ua : ∀ x, ‖(α x : ℂ)‖ = 1) (ub : ∀ x, ‖(β x : ℂ)‖ = 1) (hab : ∀ t, (α t / β t : ℂ) = C.χ₁ t / C.χ₂ t) {s : ℂ} (hs : 1 < s.re) :
    DoubleTateIntegral univ m α β Φ s = ∫ r, VoronoiWhittakerFunction C m Φ r * ((α r / C.χ₁ r : ℂ) * Complex.exp ((s - 1 / 2) * lw r)) ∂m := by
  let f : IdeleGroup₃ L × IdeleGroup₃ L → ℂ := fun x => Φ ![ideleToAdele x.1, ideleToAdele x.2] * (α x.1 * β x.2 * (abI (x.1 * x.2) : ℂ) ^ s)
  have fc : Continuous f := (h.1.comp (p_cont continuous_fst continuous_snd)).mul
    (((Units.continuous_val.comp (ca.comp continuous_fst)).mul (Units.continuous_val.comp (cb.comp continuous_snd))).mul
      ((continuous_abI_cpow s).comp (continuous_fst.mul continuous_snd)))
  have fi : Integrable f (m.prod m) := (int_all C m h hs).mono' fc.aestronglyMeasurable (.of_forall fun x => by
    simp only [f, norm_mul, ua, ub, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos₂ _)]; exact le_rfl)
  have e0 : DoubleTateIntegral univ m α β Φ s = ∫ x, ∫ y, f (x, y) ∂m ∂m := by simp only [DoubleTateIntegral, Measure.restrict_univ]; rfl
  have fi' : Integrable (fun p => f (T p)) (m.prod m) := ((mpT m).integrable_comp fc.aestronglyMeasurable).2 fi
  rw [e0, ← integral_prod _ fi, ← int_T m fc.aestronglyMeasurable, integral_prod_symm _ fi']
  refine integral_congr_ae (.of_forall fun r => ?_)
  have e1 : ∀ t : IdeleGroup₃ L, f (T (t, r)) = (Φ ![ideleToAdele (r * t), ideleToAdele t⁻¹] * (C.χ₁ t / C.χ₂ t : ℂ)) * ((α r : ℂ) * Complex.exp (s * lw r)) := fun t => by
    have ea : (α (r * t) : ℂ) * β t⁻¹ = α r * (α t / β t) := by
      rw [map_mul α, map_inv β, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv (α t : ℂ)]; ring
    simp only [f, T]
    rw [mul_inv_cancel_right, ab_exp, ea, hab]
    ring
  simp only [e1]
  rw [integral_mul_const, VoronoiWhittakerFunction]
  have c0 : (C.χ₁ r : ℂ) ≠ 0 := Units.ne_zero _
  change V C m Φ r * _ = _ * V C m Φ r * _
  rw [sq_exp]
  have : Complex.exp (s * lw r) = Complex.exp ((1 / 2 : ℂ) * lw r) * Complex.exp ((s - 1 / 2) * lw r) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [this]; field_simp
theorem Wf_smul (c : ℂ) (F : V2 L → ℂ) (x : IdeleGroup₃ L) : VoronoiWhittakerFunction C m (c • F) x = c * VoronoiWhittakerFunction C m F x := by
  simp only [VoronoiWhittakerFunction, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
theorem Wf_tr1 (t : IdeleGroup₃ L) (a : Lˣ) : VoronoiWhittakerFunction C m (tr1 t Φ) (principalIdele₂ L a) = (C.χ₁ t : ℂ)⁻¹ * ((√(abI t) : ℝ) : ℂ)⁻¹ * VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * t) := by
  have e : ∀ t', tr1 t Φ ![ideleToAdele (principalIdele₂ L a * t'), ideleToAdele t'⁻¹] = Φ ![ideleToAdele (principalIdele₂ L a * t * t'), ideleToAdele t'⁻¹] := fun t' => by
    show Φ ![ideleToAdele (principalIdele₂ L a * t') * ideleToAdele t, ideleToAdele t'⁻¹] = _
    rw [← map_mul, mul_right_comm]
  simp only [VoronoiWhittakerFunction, e, ideleNorm_mul₃, ideleNorm_principal_eq_one, one_mul, map_mul C.χ₁, Units.val_mul, Real.sqrt_one, Complex.ofReal_one, mul_one]
  have c0 : (C.χ₁ t : ℂ) ≠ 0 := Units.ne_zero _
  have s0 : ((√(abI t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ideleNorm_pos₂ t)).ne'
  field_simp
theorem Wf_tr2 [m.IsHaarMeasure] (t : IdeleGroup₃ L) (a : Lˣ) : VoronoiWhittakerFunction C m (tr2 t⁻¹ Φ) (principalIdele₂ L a) = (C.χ₂ t : ℂ) * ((√(abI t) : ℝ) : ℂ) * VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * t⁻¹) := by
  let g : IdeleGroup₃ L → ℂ := fun x => tr2 t⁻¹ Φ ![ideleToAdele (principalIdele₂ L a * x), ideleToAdele x⁻¹] * (C.χ₁ x / C.χ₂ x : ℂ)
  have e : ∀ x, g (t⁻¹ * x) = (C.χ₂ t / C.χ₁ t : ℂ) * (Φ ![ideleToAdele (principalIdele₂ L a * t⁻¹ * x), ideleToAdele x⁻¹] * (C.χ₁ x / C.χ₂ x : ℂ)) := fun x => by
    have e1 : tr2 t⁻¹ Φ ![ideleToAdele (principalIdele₂ L a * (t⁻¹ * x)), ideleToAdele (t⁻¹ * x)⁻¹] = Φ ![ideleToAdele (principalIdele₂ L a * t⁻¹ * x), ideleToAdele x⁻¹] := by
      have a1 : principalIdele₂ L a * (t⁻¹ * x) = principalIdele₂ L a * t⁻¹ * x := (mul_assoc _ _ _).symm
      have a2 : ideleToAdele (t⁻¹ * x)⁻¹ * ideleToAdele t⁻¹ = ideleToAdele x⁻¹ := by
        rw [← map_mul]; congr 1; rw [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
      show Φ ![ideleToAdele (principalIdele₂ L a * (t⁻¹ * x)), ideleToAdele (t⁻¹ * x)⁻¹ * ideleToAdele t⁻¹] = _
      rw [a1, a2]
    have c1 : (C.χ₁ t : ℂ) ≠ 0 := Units.ne_zero _
    have c2 : (C.χ₂ t : ℂ) ≠ 0 := Units.ne_zero _
    have c3 : (C.χ₂ x : ℂ) ≠ 0 := Units.ne_zero _
    show tr2 t⁻¹ Φ ![ideleToAdele (principalIdele₂ L a * (t⁻¹ * x)), ideleToAdele (t⁻¹ * x)⁻¹] * _ = _
    rw [e1]
    simp only [map_mul C.χ₁, map_mul C.χ₂, map_inv C.χ₁, map_inv C.χ₂, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  have ii := integral_mul_left_eq_self (μ := m) g t⁻¹
  simp only [e] at ii
  rw [integral_const_mul] at ii
  simp only [VoronoiWhittakerFunction, ideleNorm_mul₃, ideleNorm_principal_eq_one, one_mul, ideleNorm_inv, map_mul C.χ₁, map_inv C.χ₁, Units.val_mul, Units.val_inv_eq_inv_val, Real.sqrt_one, Complex.ofReal_one, mul_one]
  show _ * ∫ x, g x ∂m = _
  rw [← ii, Real.sqrt_inv]
  have c1 : (C.χ₁ t : ℂ) ≠ 0 := Units.ne_zero _
  have s0 : ((√(abI t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ideleNorm_pos₂ t)).ne'
  push_cast
  field_simp
theorem u_eq (sb : SchwartzTwoVariableClosure) (hΦ : IsAdelicSchwartzBruhat Φ) (D : ∀ t, D0 C (tr1 t Φ)) (m : Measure (IdeleGroup₃ L)) [hm : m.IsHaarMeasure] (t : IdeleGroup₃ L) :
    ∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * t) = (C.χ₁ t * C.χ₂ t : ℂ) * ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a * t⁻¹) := by
  have d := D t m hm
  obtain ⟨-, -, -, -, -, e⟩ := sb L Φ hΦ
  rw [(e t).1] at d
  simp only [Wf_smul, Wf_tr1, Wf_tr2, tsum_mul_left] at d
  have c1 : (C.χ₁ t : ℂ) ≠ 0 := Units.ne_zero _
  have a0 : (abI t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ideleNorm_pos₂ t).ne'
  have s0 : ((√(abI t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ideleNorm_pos₂ t)).ne'
  have ss : ((√(abI t) : ℝ) : ℂ) * ((√(abI t) : ℝ) : ℂ) = abI t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ideleNorm_pos₂ t).le]
  set X := ∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * t)
  set Y := ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a * t⁻¹)
  calc X = C.χ₁ t * ((√(abI t) : ℝ) : ℂ) * ((C.χ₁ t : ℂ)⁻¹ * ((√(abI t) : ℝ) : ℂ)⁻¹ * X) := by field_simp
    _ = C.χ₁ t * ((√(abI t) : ℝ) : ℂ) * ((abI t : ℂ)⁻¹ * ((C.χ₂ t : ℂ) * ((√(abI t) : ℝ) : ℂ) * Y)) := by rw [d]
    _ = (C.χ₁ t * C.χ₂ t : ℂ) * (((√(abI t) : ℝ) : ℂ) * ((√(abI t) : ℝ) : ℂ)) * (abI t : ℂ)⁻¹ * Y := by ring
    _ = _ := by rw [ss]; field_simp
theorem functionalEquation_m (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {W₁ W₂ c h h' : IdeleGroup₃ L → ℂ} (m₁ : Measurable W₁) (m₂ : Measurable W₂) (mh : Measurable h) (mh' : Measurable h')
    (hc : ∀ (q : Lˣ) z, c (principalIdele₂ L q * z) = c z) (hh : ∀ (q : Lˣ) z, h (principalIdele₂ L q * z) = h z) (hh' : ∀ x, h' x⁻¹ = c x * h x)
    (eq : ∀ z, ∑' q : Lˣ, W₁ (principalIdele₂ L q * z) = c z * ∑' q : Lˣ, W₂ (principalIdele₂ L q * z⁻¹))
    (i₁ : Integrable (fun x => W₁ x * h x) m) (i₂ : Integrable (fun x => W₂ x * h' x) m) :
    ∫ x, W₁ x * h x ∂m = ∫ x, W₂ x * h' x ∂m := by
  obtain ⟨c', c0, e⟩ := haar_c m
  have e' : m = (c' : ℝ≥0∞) • νA L := e
  have n0 : (c' : ℝ≥0∞) ≠ 0 := by simpa using c0
  have n1 : (c' : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [e'] at i₁ i₂
  rw [integrable_smul_measure n0 n1] at i₁ i₂
  rw [e, integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_weight_mul_eq_of_integrable m₁ m₂ mh mh' hc hh hh' eq i₁ i₂]
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

variable {m : Measure (IdeleGroup₃ L)} {C : UnitaryIdeleCharacterPair L} {Φ F : V2 L → ℂ}
def ind (U : Set ℝ) (r : IdeleGroup₃ L) : ℂ := U.indicator (fun _ => (1 : ℂ)) (lw r)
def X (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (F : V2 L → ℂ) (ρ : IdeleGroup₃ L → ℂ) (U : Set ℝ) (z : ℂ) : ℂ :=
  ∫ r, VoronoiWhittakerFunction C m F r * (ρ r * (ind U r * Complex.exp (z * lw r))) ∂m
theorem ind_m {U : Set ℝ} (mU : MeasurableSet U) : Measurable (ind U : IdeleGroup₃ L → ℂ) :=
  (measurable_const.indicator mU).comp continuous_logWeight.measurable
theorem measurable_exp_mul_lw (z : ℂ) : Measurable fun r : IdeleGroup₃ L => Complex.exp (z * lw r) :=
  Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp continuous_logWeight.measurable))
theorem int_U (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap F) {ρ : IdeleGroup₃ L → ℂ} (mρ : Measurable ρ) (uρ : ∀ r, ‖ρ r‖ = 1)
    {U : Set ℝ} (mU : MeasurableSet U) {z : ℂ} {σ : ℝ} (hσ : 1 < σ) (b : ∀ l ∈ U, z.re * l ≤ (σ - 1 / 2) * l) :
    Integrable (fun r => VoronoiWhittakerFunction C m F r * (ρ r * (ind U r * Complex.exp (z * lw r)))) m ∧
    ‖X C m F ρ U z‖ ≤ ∫ x : IdeleGroup₃ L × IdeleGroup₃ L, ‖F ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ ∂m.prod m := by
  have gm : Measurable fun r => ρ r * (ind U r * Complex.exp (z * lw r)) := mρ.mul ((ind_m mU).mul (measurable_exp_mul_lw z))
  have gb : ∀ r : IdeleGroup₃ L, ‖ρ r * (ind U r * Complex.exp (z * lw r))‖ ≤ abI r ^ (σ - 1 / 2) := fun r => by
    have p := Real.rpow_nonneg (ideleNorm_pos₂ r).le (σ - 1 / 2)
    rw [norm_mul, uρ, one_mul, norm_mul]
    by_cases e : lw r ∈ U
    · have i : ind U r = 1 := by simp [ind, e]
      rw [i, norm_one, one_mul, Complex.norm_exp, Real.rpow_def_of_pos (ideleNorm_pos₂ r)]
      refine Real.exp_le_exp.2 ?_
      have := b _ e
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [show Real.log (abI r) = lw r from rfl]; linarith
    · have i : ind U r = 0 := by simp [ind, e]
      rw [i]; simpa using p
  exact ⟨int_W m h hσ gm gb, (norm_integral_le_integral_norm _).trans (W_norm m h hσ gm gb)⟩
theorem X_add {ρ : IdeleGroup₃ L → ℂ} {U : Set ℝ} {z : ℂ} (i₁ : Integrable (fun r => VoronoiWhittakerFunction C m F r * (ρ r * (ind U r * Complex.exp (z * lw r)))) m)
    (i₂ : Integrable (fun r => VoronoiWhittakerFunction C m F r * (ρ r * (ind Uᶜ r * Complex.exp (z * lw r)))) m) :
    X C m F ρ univ z = X C m F ρ U z + X C m F ρ Uᶜ z := by
  simp only [X]
  rw [← integral_add i₁ i₂]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have : ind U r + ind Uᶜ r = ind univ r := by
    by_cases e : lw r ∈ U <;> simp [ind, e]
  simp only [← this]; ring
def r1 (ν : Hecke L) (r : IdeleGroup₃ L) : ℂ := ν.χ r
def r2 (C : UnitaryIdeleCharacterPair L) (ν : Hecke L) (r : IdeleGroup₃ L) : ℂ := (C.χ₁ r * C.χ₂ r * ν.χ r : ℂ)⁻¹
theorem r1_m (ν : Hecke L) : Measurable (r1 ν) := (Units.continuous_val.comp ν.cont).measurable
theorem r2_m (ν : Hecke L) : Measurable (r2 C ν) :=
  ((((Units.continuous_val.comp C.c₁).mul (Units.continuous_val.comp C.c₂)).mul (Units.continuous_val.comp ν.cont)).measurable).inv
theorem r1_u {ν : Hecke L} (h : CyclicBaseChange.E.IsUnitaryHeckeCharacter₄ ν) (r : IdeleGroup₃ L) : ‖r1 ν r‖ = 1 := h r
theorem r2_u {ν : Hecke L} (h : CyclicBaseChange.E.IsUnitaryHeckeCharacter₄ ν) (r : IdeleGroup₃ L) : ‖r2 C ν r‖ = 1 := by
  have := h r
  simp [r2, C.u₁, C.u₂, this]
theorem star (sb : SchwartzTwoVariableClosure) (hΦ : IsAdelicSchwartzBruhat Φ) (D : ∀ t, D0 C (tr1 t Φ)) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (ν : Hecke L)
    (hR : RankinSelbergTheory.Rap Φ) (hR' : RankinSelbergTheory.Rap (swappedFourierTransform Φ)) {U U' : Set ℝ} (mU : MeasurableSet U) (mU' : MeasurableSet U') (hU : ∀ l, l ∈ U' ↔ -l ∈ U) (z : ℂ)
    (i₁ : Integrable (fun r => VoronoiWhittakerFunction C m Φ r * (r1 ν r * (ind U r * Complex.exp (z * lw r)))) m)
    (i₂ : Integrable (fun r => VoronoiWhittakerFunction C m (swappedFourierTransform Φ) r * (r2 C ν r * (ind U' r * Complex.exp (-z * lw r)))) m) :
    X C m Φ (r1 ν) U z = X C m (swappedFourierTransform Φ) (r2 C ν) U' (-z) := by
  refine functionalEquation_m m (continuous_voronoiWhittakerFunction C m hR).measurable (continuous_voronoiWhittakerFunction C m hR').measurable ((r1_m ν).mul ((ind_m mU).mul (measurable_exp_mul_lw z)))
    ((r2_m ν).mul ((ind_m mU').mul (measurable_exp_mul_lw (-z)))) (c := fun x => (C.χ₁ x * C.χ₂ x : ℂ)) ?_ ?_ ?_ (u_eq sb hΦ D m) i₁ i₂
  · intro q x
    have := congrArg Units.val (C.rat q)
    simp only [Units.val_mul, Units.val_one] at this
    simp only [map_mul C.χ₁, map_mul C.χ₂, Units.val_mul]
    calc _ = ((C.χ₁ (principalIdele₂ L q) : ℂ) * C.χ₂ (principalIdele₂ L q)) * (C.χ₁ x * C.χ₂ x) := by ring
      _ = _ := by rw [this, one_mul]
  · intro q x
    simp only [r1, ind, logWeight_mul, lw_ratI_eq_zero, zero_add, map_mul ν.χ, ν.triv, one_mul]
  · intro x
    have e : ind U' x⁻¹ = ind U x := by
      by_cases p : lw x ∈ U
      · have : lw x⁻¹ ∈ U' := (hU _).2 (by rwa [logWeight_inv, neg_neg])
        simp [ind, p, this]
      · have : lw x⁻¹ ∉ U' := fun q => p (by simpa [logWeight_inv] using (hU _).1 q)
        simp [ind, p, this]
    simp only [r2, r1, e, logWeight_inv, map_inv C.χ₁, map_inv C.χ₂, map_inv ν.χ, Units.val_inv_eq_inv_val]
    push_cast
    have c1 : (C.χ₁ x : ℂ) ≠ 0 := Units.ne_zero _
    have c2 : (C.χ₂ x : ℂ) ≠ 0 := Units.ne_zero _
    have c3 : (ν.χ x : ℂ) ≠ 0 := Units.ne_zero _
    rw [show -z * -(lw x : ℂ) = z * lw x by ring]
    field_simp
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

variable {m : Measure (IdeleGroup₃ L)} {C : UnitaryIdeleCharacterPair L} {Φ F : V2 L → ℂ}
theorem zr1 (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap Φ) {ν : Hecke L} (hν : IsUnitaryHeckeCharacter₄ ν) {s : ℂ} (hs : 1 < s.re) :
    DoubleTateIntegral univ m (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ s = X C m Φ (r1 ν) univ (s - 1 / 2) := by
  rw [zr C m h (C.c₁.mul ν.cont) (C.c₂.mul ν.cont) (fun x => by simp [C.u₁, hν x]) (fun x => by simp [C.u₂, hν x]) (fun t => ?_) hs]
  · refine integral_congr_ae (.of_forall fun r => ?_)
    have c1 : (C.χ₁ r : ℂ) ≠ 0 := Units.ne_zero _
    have : (((C.χ₁ * ν.χ) r : ℂˣ) : ℂ) / C.χ₁ r = r1 ν r := by
      simp only [MonoidHom.mul_apply, Units.val_mul, r1]; field_simp
    have i : ind univ r = 1 := by simp [ind]
    beta_reduce
    rw [this, i, one_mul]
  · have c1 : (ν.χ t : ℂ) ≠ 0 := Units.ne_zero _
    have c2 : (C.χ₂ t : ℂ) ≠ 0 := Units.ne_zero _
    simp only [MonoidHom.mul_apply, Units.val_mul]; field_simp
theorem zr2 (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap (swappedFourierTransform Φ)) {ν : Hecke L} (hν : IsUnitaryHeckeCharacter₄ ν) {s : ℂ} (hs : s.re < 0) :
    DoubleTateIntegral univ m (C.χ₂ * ν.χ)⁻¹ (C.χ₁ * ν.χ)⁻¹ (swappedFourierTransform Φ) (1 - s) = X C m (swappedFourierTransform Φ) (r2 C ν) univ (1 / 2 - s) := by
  have hs' : 1 < (1 - s).re := by simp; linarith
  rw [zr C m h (C.c₂.mul ν.cont).inv (C.c₁.mul ν.cont).inv (fun x => by simp [C.u₂, hν x]) (fun x => by simp [C.u₁, hν x]) (fun t => ?_) hs']
  · refine integral_congr_ae (.of_forall fun r => ?_)
    have c1 : (C.χ₁ r : ℂ) ≠ 0 := Units.ne_zero _
    have c2 : (C.χ₂ r : ℂ) ≠ 0 := Units.ne_zero _
    have c3 : (ν.χ r : ℂ) ≠ 0 := Units.ne_zero _
    have : ((((C.χ₂ * ν.χ)⁻¹) r : ℂˣ) : ℂ) / C.χ₁ r = r2 C ν r := by
      simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul, r2]; field_simp
    have i : ind univ r = 1 := by simp [ind]
    beta_reduce
    rw [this, i, one_mul, show (1 - s - 1 / 2 : ℂ) = 1 / 2 - s by ring]
  · have c1 : (C.χ₁ t : ℂ) ≠ 0 := Units.ne_zero _
    have c2 : (C.χ₂ t : ℂ) ≠ 0 := Units.ne_zero _
    have c3 : (ν.χ t : ℂ) ≠ 0 := Units.ne_zero _
    simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul]; field_simp
theorem i_pos (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap F) {ρ : IdeleGroup₃ L → ℂ} (mρ : Measurable ρ) (uρ : ∀ r, ‖ρ r‖ = 1)
    {U : Set ℝ} (mU : MeasurableSet U) (hU : U ⊆ Ici 0) (z : ℂ) :
    Integrable (fun r => VoronoiWhittakerFunction C m F r * (ρ r * (ind U r * Complex.exp (z * lw r)))) m :=
  (int_U C m h mρ uρ mU (z := z) (σ := max (z.re + 1 / 2) 2) (lt_of_lt_of_le one_lt_two (le_max_right _ _)) fun l hl =>
    mul_le_mul_of_nonneg_right (by linarith [le_max_left (z.re + 1 / 2) 2]) (hU hl)).1
theorem i_all (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap F) {ρ : IdeleGroup₃ L → ℂ} (mρ : Measurable ρ) (uρ : ∀ r, ‖ρ r‖ = 1)
    {U : Set ℝ} (mU : MeasurableSet U) {z : ℂ} (hz : 1 / 2 < z.re) :
    Integrable (fun r => VoronoiWhittakerFunction C m F r * (ρ r * (ind U r * Complex.exp (z * lw r)))) m :=
  (int_U C m h mρ uρ mU (z := z) (σ := z.re + 1 / 2) (by linarith) fun l hl => by ring_nf; exact le_rfl).1
theorem X_ent (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (h : RankinSelbergTheory.Rap F) {ρ : IdeleGroup₃ L → ℂ} (mρ : Measurable ρ) (uρ : ∀ r, ‖ρ r‖ = 1)
    {U : Set ℝ} (mU : MeasurableSet U) (hU : U ⊆ Ici 0) : Differentiable ℂ (X C m F ρ U) := by
  have := ent (μ := m) (f := fun r => VoronoiWhittakerFunction C m F r * (ρ r * ind U r)) (l := lw) continuous_logWeight.measurable fun b =>
    (i_pos C m h mρ uρ mU hU (b : ℂ)).congr (.of_forall fun r => by ring)
  have e : X C m F ρ U = fun s => ∫ x, VoronoiWhittakerFunction C m F x * (ρ x * ind U x) * Complex.exp (s * lw x) ∂m :=
    funext fun z => integral_congr_ae (.of_forall fun r => by beta_reduce; ring)
  rw [e]; exact this
theorem m1' (sb : SchwartzTwoVariableClosure) : M1 := fun L _ _ C m N a b hm hN => by
  have h1 : 1 < max (max b (1 - a)) 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hb : b ≤ max (max b (1 - a)) 2 := (le_max_left _ _).trans (le_max_left _ _)
  have ha : 1 - a ≤ max (max b (1 - a)) 2 := (le_max_right _ _).trans (le_max_left _ _)
  set σ := max (max b (1 - a)) 2
  obtain ⟨k, c, H⟩ := wS' L C m N hm hN σ h1
  refine ⟨k, c + c, fun ν Φ A hν hS hD hB hB' => ?_⟩
  obtain ⟨hSw, -, hSB, -⟩ := sb L Φ hS
  have R := hSB.1
  have R' := (sb L _ hSw).2.2.1.1
  have u1 := r1_u hν
  have u2 := r2_u (C := C) hν
  have m1 := r1_m ν
  have m2 := r2_m (C := C) ν
  have I1 : Ioi (0 : ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
  refine ⟨fun s => X C m Φ (r1 ν) (Ici 0) (s - 1 / 2) + X C m (swappedFourierTransform Φ) (r2 C ν) (Ioi 0) (1 / 2 - s), ⟨?_, fun s hs => ?_, fun s hs => ?_⟩, fun s p q => ?_⟩
  · exact ((X_ent C m R m1 u1 measurableSet_Ici subset_rfl).comp (differentiable_id.sub_const _)).add
      ((X_ent C m R' m2 u2 measurableSet_Ioi I1).comp (differentiable_id.const_sub _))
  · have hz : 1 / 2 < (s - 1 / 2).re := by simp; linarith
    rw [zr1 C m R hν hs, X_add (U := Ici 0) (i_pos C m R m1 u1 measurableSet_Ici subset_rfl _) (i_all C m R m1 u1 measurableSet_Ici.compl hz),
      compl_Ici, star sb hS hD m ν R R' measurableSet_Iio measurableSet_Ioi (fun l => by simp) _ (i_all C m R m1 u1 measurableSet_Iio hz)
        (i_pos C m R' m2 u2 measurableSet_Ioi I1 _), show -(s - 1 / 2) = 1 / 2 - s by ring]
  · have hz : 1 / 2 < (1 / 2 - s).re := by simp; linarith
    have st := star sb hS hD m ν R R' (U := Ici 0) (U' := Iic 0) measurableSet_Ici measurableSet_Iic (fun l => by simp) (s - 1 / 2)
      (i_pos C m R m1 u1 measurableSet_Ici subset_rfl _)
      (by rw [show -(s - 1 / 2) = 1 / 2 - s by ring]; exact i_all C m R' m2 u2 measurableSet_Iic hz)
    rw [show -(s - 1 / 2) = 1 / 2 - s by ring] at st
    rw [zr2 C m R' hν hs, X_add (U := Ioi 0) (i_pos C m R' m2 u2 measurableSet_Ioi I1 _) (i_all C m R' m2 u2 measurableSet_Ioi.compl hz), compl_Ioi]
    beta_reduce
    rw [st]; ring
  · have b1 := (int_U C m R m1 u1 measurableSet_Ici (z := s - 1 / 2) h1 fun l hl => mul_le_mul_of_nonneg_right (by simp; linarith) hl).2
    have b2 := (int_U C m R' m2 u2 measurableSet_Ioi (z := 1 / 2 - s) h1 fun l hl => mul_le_mul_of_nonneg_right (by simp; linarith) (I1 hl)).2
    have c1 := (H Φ A R.1 hB).2.2.2.2
    have c2 := (H (swappedFourierTransform Φ) A R'.1 hB').2.2.2.2
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ c * A + c * A := add_le_add (b1.trans c1) (b2.trans c2)
      _ = _ := by ring
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiIdeleWeight
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector Bd Lev wt inf fin mv rv ν1 νA)
open RankinSelbergTheory.D (lg p1 spI)
variable {L : Type} [Field L] [NumberField L]

variable {m : Measure (IdeleGroup₃ L)} {C : UnitaryIdeleCharacterPair L} {Φ F : V2 L → ℂ}
theorem lattice_principalIdeles : BaseChangeAndInduction.GL2ConverseAnalysis.Lat (principalIdele₂ L).range (aI : ℝ → IdeleGroup₃ L) (lw : IdeleGroup₃ L → ℝ) where
  fin Q q := ((finite_principalIdele_mem_compact q).image (principalIdele₂ L)).subset (by rintro _ ⟨a, γ, rfl⟩; exact ⟨γ, a, rfl⟩)
  cpt := by
    obtain ⟨K, c, h⟩ := idele_cpt (K := L)
    exact ⟨K, c, fun x => by obtain ⟨q, t, e⟩ := h x; exact ⟨principalIdele₂ L q, ⟨q, rfl⟩, t, e⟩⟩
  ac := continuous_archimedeanScalarIdele
  am := archimedeanScalarIdele_add
  lc := continuous_logWeight
  lm := logWeight_mul
  lg := by rintro _ ⟨γ, rfl⟩; exact lw_ratI_eq_zero γ
  la := ⟨dK L, d_pos, fun t => by rw [lw, ideleNorm_archimedeanScalar, Real.log_exp]⟩
theorem summable_continuous_voronoiSum (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [hm : m.IsHaarMeasure] (h : RankinSelbergTheory.Rap F) :
    (∀ t, Summable fun a : Lˣ => VoronoiWhittakerFunction C m F (principalIdele₂ L a * t)) ∧ Continuous fun t => ∑' a : Lˣ, VoronoiWhittakerFunction C m F (principalIdele₂ L a * t) := by
  obtain ⟨hc, N, hN, hk⟩ := h
  obtain ⟨k, c, H⟩ := wS' L C m N hm hN 2 one_lt_two
  obtain ⟨A, hA⟩ := hk k
  obtain ⟨-, a, b, -⟩ := H F A hc hA
  exact ⟨fun t => (a t).of_norm, b⟩
theorem gauss {f : IdeleGroup₃ L → ℂ} {b : ℝ} (h : Integrable (fun x => f x * Complex.exp (b * lw x)) m) :
    Integrable (fun x => f x * Complex.exp (-(lw x : ℂ) ^ 2)) m := by
  have lc := continuous_logWeight (L := L)
  have := h.bdd_mul (f := fun x => Complex.exp ((-lw x ^ 2 - b * lw x : ℝ))) (c := Real.exp (b ^ 2))
    (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun x => by
      rw [Complex.norm_exp_ofReal, Real.exp_le_exp]; nlinarith [sq_nonneg (lw x + b), sq_nonneg (lw x), sq_nonneg b])
  refine this.congr (.of_forall fun x => ?_)
  simp only []; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
def Y1 (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Φ : V2 L → ℂ) (ν : Hecke L) (x : IdeleGroup₃ L) : ℂ := VoronoiWhittakerFunction C m Φ x * r1 ν x
def Y2 (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Φ : V2 L → ℂ) (ν : Hecke L) (x : IdeleGroup₃ L) : ℂ := VoronoiWhittakerFunction C m (swappedFourierTransform Φ) x⁻¹ * r2 C ν x⁻¹
theorem ind_univ (r : IdeleGroup₃ L) : ind univ r = 1 := by simp [ind]
theorem integrable_twistedVoronoi_mul_exp (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (R : RankinSelbergTheory.Rap Φ) {ν : Hecke L} (hν : IsUnitaryHeckeCharacter₄ ν) {z : ℂ} (hz : 1 / 2 < z.re) :
    Integrable (fun x => Y1 C m Φ ν x * Complex.exp (z * lw x)) m :=
  (i_all C m R (r1_m ν) (r1_u hν) MeasurableSet.univ hz).congr (.of_forall fun r => by
    beta_reduce; rw [ind_univ, one_mul, Y1]; ring)
theorem Y2_int (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] (R : RankinSelbergTheory.Rap (swappedFourierTransform Φ)) {ν : Hecke L} (hν : IsUnitaryHeckeCharacter₄ ν) {z : ℂ} (hz : z.re < -(1 / 2)) :
    Integrable (fun x => Y2 C m Φ ν x * Complex.exp (z * lw x)) m := by
  have := haar_inv m
  have hz' : 1 / 2 < (-z).re := by simp; linarith
  refine (i_all C m R (r2_m (C := C) ν) (r2_u (C := C) hν) MeasurableSet.univ hz').comp_inv.congr (.of_forall fun r => ?_)
  beta_reduce; rw [ind_univ, one_mul, Y2, logWeight_inv]
  push_cast
  rw [show -z * -(lw r : ℂ) = z * lw r by ring]; ring
theorem mellin_gaussian_weighted_integrals_eq (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [hm : m.IsHaarMeasure] (R : RankinSelbergTheory.Rap Φ) (R' : RankinSelbergTheory.Rap (swappedFourierTransform Φ)) {ν : Hecke L} (hν : IsUnitaryHeckeCharacter₄ ν)
    (hE : Ent (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) Φ) :
    ∫ x, Y1 C m Φ ν x * Complex.exp (-(lw x : ℂ) ^ 2) ∂m = ∫ x, Y2 C m Φ ν x * Complex.exp (-(lw x : ℂ) ^ 2) ∂m := by
  have := haar_inv m
  obtain ⟨E, Ep, Ed, E1, E2⟩ := hE m hm
  obtain ⟨C₀, N₀, hb⟩ := Ep (-(1 / 2)) (3 / 2)
  refine BaseChangeAndInduction.GL2ConverseAnalysis.am2 (μ := m) continuous_logWeight.measurable (a := -1) (b := 1) (C := C₀) (N := N₀) (Λ := fun s => E (s + 1 / 2)) (by norm_num)
    (Ed.comp (differentiable_id.add_const _)) (fun s p q => ?_) ?_ ?_ (fun s p => ?_) (fun s p => ?_)
  · have := hb (s + 1 / 2) (by simp; linarith) (by simp; linarith)
    simpa using this
  · simpa using integrable_twistedVoronoi_mul_exp C m R hν (z := 1) (by norm_num)
  · simpa using Y2_int C m R' hν (z := -1) (by norm_num)
  · have h1 : 1 < (s + 1 / 2).re := by simp [p] <;> norm_num
    beta_reduce
    rw [E1 _ h1, zr1 C m R hν h1, X, show s + 1 / 2 - 1 / 2 = s by ring]
    refine integral_congr_ae (.of_forall fun r => ?_)
    beta_reduce; rw [ind_univ, one_mul, Y1]; ring
  · have h1 : (s + 1 / 2).re < 0 := by simp [p] <;> norm_num
    beta_reduce
    rw [E2 _ h1, zr2 C m R' hν h1, X, show (1 / 2 - (s + 1 / 2) : ℂ) = -s by ring,
      ← integral_inv_eq_self _ m]
    refine integral_congr_ae (.of_forall fun r => ?_)
    beta_reduce; rw [ind_univ, one_mul, Y2, logWeight_inv]
    push_cast
    rw [show -s * -(lw r : ℂ) = s * lw r by ring]; ring
theorem m2' (sb : SchwartzTwoVariableClosure) : M2 := fun L _ _ C Φ hS hE m hm => by
  obtain ⟨hSw, -, hSB, -⟩ := sb L Φ hS
  have R := hSB.1
  have R' := (sb L _ hSw).2.2.1.1
  have := haar_inv m
  obtain ⟨s1, c1⟩ := summable_continuous_voronoiSum C m R
  obtain ⟨s2, c2⟩ := summable_continuous_voronoiSum C m R'
  let cc : IdeleGroup₃ L → ℂ := fun x => (C.χ₁ x * C.χ₂ x : ℂ)
  have ccc : Continuous cc := (Units.continuous_val.comp C.c₁).mul (Units.continuous_val.comp C.c₂)
  have ccr : ∀ (q : Lˣ) x, cc (principalIdele₂ L q * x) = cc x := fun q x => by
    have := congrArg Units.val (C.rat q)
    simp only [Units.val_mul, Units.val_one] at this
    simp only [cc, map_mul C.χ₁, map_mul C.χ₂, Units.val_mul]
    calc _ = ((C.χ₁ (principalIdele₂ L q) : ℂ) * C.χ₂ (principalIdele₂ L q)) * (C.χ₁ x * C.χ₂ x) := by ring
      _ = _ := by rw [this, one_mul]
  let gs : IdeleGroup₃ L → ℂ := fun x => Complex.exp (-(lw x : ℂ) ^ 2)
  have gc : Continuous gs := by
    have := continuous_logWeight (L := L)
    fun_prop
  let Ψ : IdeleGroup₃ L → ℂ := fun x => (VoronoiWhittakerFunction C m Φ x - cc x * VoronoiWhittakerFunction C m (swappedFourierTransform Φ) x⁻¹) * gs x
  let T : IdeleGroup₃ L → ℂ := fun x => ((∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * x)) - cc x * ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a * x⁻¹)) * gs x
  have y12 : ∀ (ν : Hecke L) x, Y2 C m Φ ν x = cc x * VoronoiWhittakerFunction C m (swappedFourierTransform Φ) x⁻¹ * ν.χ x := fun ν x => by
    simp only [Y2, r2, cc, map_inv C.χ₁, map_inv C.χ₂, map_inv ν.χ, Units.val_inv_eq_inv_val]
    have c1 : (C.χ₁ x : ℂ) ≠ 0 := Units.ne_zero _
    have c2 : (C.χ₂ x : ℂ) ≠ 0 := Units.ne_zero _
    have c3 : (ν.χ x : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  let ν₀ : Hecke L := ⟨1, continuous_const, fun _ => rfl⟩
  have u₀ : IsUnitaryHeckeCharacter₄ ν₀ := fun a => by simp [ν₀]
  have i₁ := gauss (b := 1) (by simpa using integrable_twistedVoronoi_mul_exp C m R u₀ (z := 1) (by norm_num))
  have i₂ := gauss (b := -1) (by simpa using Y2_int C m R' u₀ (z := -1) (by norm_num))
  have hΨ : Integrable Ψ m := (i₁.sub i₂).congr (.of_forall fun x => by
    simp only [Pi.sub_apply, Ψ, y12, Y1, r1, gs, ν₀]; simp; ring)
  have z := BaseChangeAndInduction.GL2ConverseAnalysis.Lat.am1 lattice_principalIdeles (μ := m) hΨ (fun χ u t => ?_) (T := T)
    ((c1.sub (ccc.mul (c2.comp continuous_inv))).mul gc) (.of_forall fun x => ?_)
  · have e1 : T 1 = ((∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a)) - ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a)) := by
      have l1 : lw (1 : IdeleGroup₃ L) = 0 := by rw [lw, ideleNorm_one₂, Real.log_one]
      simp [T, cc, gs, l1]
    rw [e1, sub_eq_zero] at z
    exact z
  · let ν : Hecke L := ⟨χ.toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 u.1, fun a => Units.ext (t _ ⟨a, rfl⟩)⟩
    have e : ∀ x, (ν.χ x : ℂ) = χ x := fun x => rfl
    have uν : IsUnitaryHeckeCharacter₄ ν := fun a => u.2 a
    have j1 := gauss (b := 1) (by simpa using integrable_twistedVoronoi_mul_exp C m R uν (z := 1) (by norm_num))
    have j2 := gauss (b := -1) (by simpa using Y2_int C m R' uν (z := -1) (by norm_num))
    have := mellin_gaussian_weighted_integrals_eq C m R R' uν (hE ν uν)
    rw [← sub_eq_zero, ← integral_sub j1 j2] at this
    rw [← this]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Ψ, y12, Y1, r1, gs, e]; ring
  · have e := (Equiv.ofInjective (principalIdele₂ L) RankinSelbergTheory.D.rationalIdele_injective).tsum_eq (fun γ : (principalIdele₂ L).range => Ψ (γ * x))
    have e' : ∑' γ : (principalIdele₂ L).range, Ψ (γ * x) = ∑' a : Lˣ, Ψ (principalIdele₂ L a * x) := e.symm
    rw [e']
    have p : ∀ a : Lˣ, Ψ (principalIdele₂ L a * x) = (VoronoiWhittakerFunction C m Φ (principalIdele₂ L a * x) - cc x * VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a⁻¹ * x⁻¹)) * gs x := fun a => by
      have l : gs (principalIdele₂ L a * x) = gs x := by simp only [gs, logWeight_mul, lw_ratI_eq_zero, zero_add]
      simp only [Ψ, ccr, l, mul_inv, map_inv]
    simp only [p]
    have s2' : Summable fun a : Lˣ => VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a⁻¹ * x⁻¹) :=
      (Equiv.inv Lˣ).summable_iff.2 (s2 x⁻¹)
    have t : ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a⁻¹ * x⁻¹) = ∑' a : Lˣ, VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a * x⁻¹) :=
      (Equiv.inv Lˣ).tsum_eq (fun a : Lˣ => VoronoiWhittakerFunction C m (swappedFourierTransform Φ) (principalIdele₂ L a * x⁻¹))
    rw [tsum_mul_right, (s1 x).tsum_sub (s2'.mul_left _), tsum_mul_left, t]
end CyclicBaseChange.E.VoronoiIdeleWeight
end
end
section
noncomputable section
namespace CyclicBaseChange.E
theorem wS : VoronoiSumProperties := VoronoiIdeleWeight.wS'
theorem m1 (sb : SchwartzTwoVariableClosure) : M1 := VoronoiIdeleWeight.m1' sb
theorem m2 (sb : SchwartzTwoVariableClosure) : M2 := VoronoiIdeleWeight.m2' sb
end CyclicBaseChange.E
end
end
