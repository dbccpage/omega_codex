import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.HaarDensity

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal NNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

namespace LocalHaarMeasure
variable {v : Place E}

theorem scal (a : Loc v) (ha : a ≠ 0) : (volume : Measure (Loc v)).map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • volume := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, smul_eq_mul, ← norm_inv, ofReal_norm, ← volume_mul,
    ← Set.preimage_smul₀ ha]
  rfl

theorem emb : MeasurableEmbedding (fun x : GL (Fin r) (Loc v) => (of.symm x.1 : Mv r v)) := openEmb.measurableEmbedding

instance instSecondCountableTopologyGeneralLinearGroupFinLoc : SecondCountableTopology (GL (Fin r) (Loc v)) := openEmb.isEmbedding.secondCountableTopology
instance instLocallyCompactSpaceGeneralLinearGroupFinLoc : LocallyCompactSpace (GL (Fin r) (Loc v)) := openEmb.locallyCompactSpace

theorem norm_iff {x : Mv r v} : ‖x‖ ≤ 1 ↔ ∀ i j, ‖x i j‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one]

theorem image_K : (fun x : GL (Fin r) (Loc v) => (of.symm x.1 : Mv r v)) '' (maximalCompact r v) = {x | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} := by
  ext x
  rw [Set.mem_ofPred_eq, norm_iff]
  exact Grand.Jacquet.exists_compact_iff (A := of x)

theorem mem_K {x : GL (Fin r) (Loc v)} : x ∈ maximalCompact r v ↔ (∀ i j, ‖x.1 i j‖ ≤ 1) ∧ ‖x.1.det‖ = 1 := by
  rw [← Grand.Jacquet.exists_compact_iff]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨k, hk, e⟩ => Units.ext e ▸ hk⟩

theorem meas_U : MeasurableSet {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} :=
  ((isClosed_le continuous_norm continuous_const).inter (isClosed_eq continuous_det_of.norm continuous_const)).measurableSet

theorem vol_ball : volume {x : Mv r v | ‖x‖ ≤ 1} = 1 := by
  have : {x : Mv r v | ‖x‖ ≤ 1} = Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : Loc v) 1 := by
    ext x; simp [norm_iff]
  rw [this, volume_pi_pi]
  simp only [volume_pi_pi, volume_ball, Finset.prod_const_one]

theorem vol_U_le : volume {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} ≤ 1 :=
  (measure_mono fun _ h => h.1).trans vol_ball.le

theorem one_le : 1 ≤ 2 ^ r * volume {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} := by
  have h : {x : Mv r v | ‖x‖ ≤ 1} ⊆ ⋃ ε : Fin r → Bool, (fun x => x + (of.symm (diagonal fun i => if ε i then 1 else 0) : Mv r v)) ⁻¹'
      {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} := by
    intro x hx
    obtain ⟨ε, hε⟩ := exists_shift (of x)
    have h1 : ∀ i j, ‖(of x + diagonal fun i => if ε i then (1 : Loc v) else 0) i j‖ ≤ 1 := by
      intro i j
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_iff.1 hx i j) ?_)
      rw [diagonal_apply]
      split_ifs <;> simp
    exact Set.mem_iUnion.2 ⟨ε, norm_iff.2 h1, le_antisymm (norm_det_le _ h1) hε⟩
  refine vol_ball.ge.trans ((measure_mono h).trans ((measure_iUnion_le _).trans ?_))
  simp only [measure_preimage_add_right]
  simp

theorem vol_U_ne : volume {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1} ≠ 0 := by
  intro h
  have := one_le (r := r) (v := v)
  simp [h] at this

theorem one : muAt r v (maximalCompact r v) = 1 := by
  rw [muAt, Measure.smul_apply, emb.comap_apply, image_K, withDensity_apply _ meas_U,
    setLIntegral_congr_fun meas_U (g := fun _ => 1) (fun x hx => by simp [← ofReal_norm, hx.2]), setLIntegral_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel vol_U_ne (vol_U_le.trans_lt ENNReal.one_lt_top).ne

theorem cl (g : Matrix (Fin r) (Fin r) (Loc v)) : Continuous fun x : Mv r v => (of.symm (g * of x) : Mv r v) :=
  continuous_const.matrix_mul (continuous_id : Continuous fun y : Matrix (Fin r) (Fin r) (Loc v) => y)
theorem cr (g : Matrix (Fin r) (Fin r) (Loc v)) : Continuous fun x : Mv r v => (of.symm (of x * g) : Mv r v) :=
  (continuous_id : Continuous fun y : Matrix (Fin r) (Fin r) (Loc v) => y).matrix_mul continuous_const

instance : (muAt r v).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun g s hs => ?_
  rw [muAt, Measure.smul_apply, Measure.smul_apply, emb.comap_apply, emb.comap_apply,
    ← dens_inv volume (fun x => of.symm (g.1 * of x)) (cl g.1).measurable _ (det_ne g)
      (fun x => det_mul _ _) (left_map volume scal g) _ (emb.measurableSet_image.2 hs)]
  congr 2
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g * y, hy, rfl⟩
  · rintro ⟨y, hy, e⟩
    refine ⟨g⁻¹ * y, by simpa using hy, ?_⟩
    have e' : y.1 = g.1 * of x := e
    show (g⁻¹ * y).1 = of x
    rw [Units.val_mul, e', Units.inv_mul_cancel_left]

instance : (muAt r v).IsMulRightInvariant := by
  refine (forall_measure_preimage_mul_right_iff _).1 fun g s hs => ?_
  rw [muAt, Measure.smul_apply, Measure.smul_apply, emb.comap_apply, emb.comap_apply,
    ← dens_inv volume (fun x => of.symm (of x * g.1)) (cr g.1).measurable _ (det_ne g)
      (fun x => (det_mul _ _).trans (mul_comm _ _)) (right_map volume scal g) _ (emb.measurableSet_image.2 hs)]
  congr 2
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y * g, hy, rfl⟩
  · rintro ⟨y, hy, e⟩
    refine ⟨y * g⁻¹, by simpa using hy, ?_⟩
    have e' : y.1 = of x * g.1 := e
    show (y * g⁻¹).1 = of x
    rw [Units.val_mul, e', Units.mul_inv_cancel_right]

instance : (muAt r v).IsHaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior _ _ Bounded.isCompact_maximalCompact
    (by rw [Bounded.isOpen_maximalCompact.interior_eq]; exact ⟨1, one_mem _⟩) (by simp [one]) (by simp [one])

instance : (muAt r v).IsInvInvariant := Maass.Adelic.AdelicHaarMeasure.invInvariant _

theorem int (F : GL (Fin r) (Loc v) → ℂ) : intAt F = ∫ x, F x ∂muAt r v := by
  have hr : MeasurableSet {x : Mv r v | (of x).det ≠ 0} := (isOpen_ne_fun continuous_det_of continuous_const).measurableSet
  have e : ∀ x, F x = (fun y : Mv r v => if h : IsUnit (of y) then F h.unit else 0) (of.symm x.1) := fun x => by
    have : IsUnit (of (of.symm x.1)) := x.isUnit
    simp only [dite_eq_left this]
    exact congrArg F (Units.ext rfl)
  rw [intAt, muAt, integral_smul_measure, ENNReal.toReal_inv, Measure.real]
  congr 1
  rw [integral_congr_ae (Eventually.of_forall e), ← emb.integral_map (fun y : Mv r v => if h : IsUnit (of y) then F h.unit else 0),
    emb.map_comap, range_val, restrict_withDensity hr,
    integral_withDensity_eq_integral_toReal_smul dens_meas, ← integral_indicator hr]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : IsUnit (of x)
    · have : x ∈ {x : Mv r v | (of x).det ≠ 0} := ((isUnit_iff_isUnit_det _).1 h).ne_zero
      simp [h, Set.indicator_of_mem this]
    · simp [h, Set.indicator]
  · filter_upwards [ae_restrict_mem hr] with x hx
    exact ENNReal.inv_lt_top.2 (ENNReal.pow_pos (by simpa using hx) _)

theorem le (F : Mv r v → ℝ≥0∞) : ∫⁻ x, F (of.symm x.1) * ‖x.1.det‖ₑ ^ r ∂muAt r v ≤ 2 ^ r * ∫⁻ x, F x := by
  rw [muAt, lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul' ?_ ?_
  · rw [ENNReal.inv_le_iff_le_mul (fun _ => vol_U_ne) (fun _ => by simp), mul_comm]
    exact one_le
  · refine (emb.lintegral_map (fun y => F y * ‖(of y).det‖ₑ ^ r)).ge.trans ?_
    rw [emb.map_comap]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ((lintegral_withDensity_le_lintegral_mul _ dens_meas _).trans
      (lintegral_mono fun x => ?_))
    simp only [Pi.mul_apply]
    rw [mul_left_comm]
    exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)

theorem split : MeasurePreserving (fun p : GA r E × GL (Fin r) (Loc v) => p.1 * matrixAt v p.2)
    ((Measure.haar.restrict (comp v ⁻¹' maximalCompact r v)).prod (muAt r v)) .haar := by
  have hJ : Measurable (matrixAt v : GL (Fin r) (Loc v) → GA r E) := continuous_matrixAt.measurable
  refine ⟨measurable_fst.mul (hJ.comp measurable_snd), ?_⟩
  rw [key .haar (muAt r v) _ hJ _ (Grand.Jacquet.measurableSet_compact v) 1, one_smul]
  intro y
  rw [← one (r := r) (v := v), ← measure_preimage_mul _ (comp v y) (maximalCompact r v : Set _), ← Measure.measure_preimage_inv _ (_ ⁻¹' _)]
  congr 1
  ext x
  simp [comp_matrixAt]

end LocalHaarMeasure

theorem s_haar : St_haar E :=
  ⟨fun _ _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, fun _ _ => LocalHaarMeasure.one, fun _ _ => LocalHaarMeasure.int,
    fun _ _ => LocalHaarMeasure.le, fun _ _ => LocalHaarMeasure.split⟩

end GeneralLinearForms.Arcs
