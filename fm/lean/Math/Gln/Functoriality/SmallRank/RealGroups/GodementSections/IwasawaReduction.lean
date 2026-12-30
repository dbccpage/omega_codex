import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IteratedTateEquation
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.HaarMeasureGLn
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def nd (g : G 𝕜 n) : ℝ≥0∞ := ENNReal.ofReal (‖dt g‖ ^ (dk 𝕜 * n))
variable (𝕜 n) in
def LebesgueHaarComparison : Prop := ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : (Fin n → Fin n → 𝕜) → ℝ≥0∞, Measurable f →
    ∫⁻ g, f g.val * nd g ∂μG 𝕜 n = c * ∫⁻ x, f x
theorem detModulus_ne_zero (g : G 𝕜 n) : nd g ≠ 0 := by
  have : 0 < ‖dt g‖ := norm_pos_iff.2 g.det_ne_zero
  simp only [nd, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
theorem nd_ne_top (g : G 𝕜 n) : nd g ≠ ∞ := ENNReal.ofReal_ne_top
theorem detModulus_mul (g h : G 𝕜 n) : nd (g * h) = nd g * nd h := by
  rw [nd, nd, nd, ← ENNReal.ofReal_mul (by positivity), ArchimedeanLocalAssembly.determinant_mul_eq, norm_mul, mul_pow]
theorem detModulus_inv (g : G 𝕜 n) : nd g⁻¹ = (nd g)⁻¹ := by
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [← detModulus_mul, inv_mul_cancel]; simp [nd, dt]
theorem measurable_sw (A B : Matrix (Fin n) (Fin n) 𝕜) : Measurable (sw A B) :=
  (continuous_sw₃.comp ((continuous_const (y := (A, B))).prodMk continuous_id)).measurable
theorem measurable_matrix_entries : Measurable fun g : G 𝕜 n => (of.symm g.val : Mt 𝕜 n) := by
  have cv : Continuous fun g : G 𝕜 n => (g.val : Matrix (Fin n) (Fin n) 𝕜) := Units.continuous_val
  exact (show Continuous fun g : G 𝕜 n => (of.symm g.val : Mt 𝕜 n) from cv).measurable
theorem map_volume_mul_left_mul_right (h : LebesgueHaarComparison 𝕜 n) [(μG 𝕜 n).IsMulRightInvariant] (A B : G 𝕜 n) :
    (volume : Measure (Mt 𝕜 n)).map (sw A.val B.val) = (nd A * nd B)⁻¹ • volume := by
  obtain ⟨c, c0, c1, h⟩ := h
  refine Measure.ext fun s hs => ?_
  have mi : Measurable (s.indicator (1 : Mt 𝕜 n → ℝ≥0∞)) := measurable_one.indicator hs
  have k : ∀ φ : Mt 𝕜 n → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (sw A.val B.val x) = (nd A * nd B)⁻¹ * ∫⁻ x, φ x := by
    intro φ mφ
    have e1 := h _ (mφ.comp (measurable_sw A.val B.val))
    have e2 := h _ mφ
    have e3 : ∫⁻ g, φ (sw A.val B.val g.val) * nd g ∂μG 𝕜 n = ∫⁻ g, φ g.val * nd g * (nd A * nd B)⁻¹ ∂μG 𝕜 n := by
      have mF : Measurable fun g : G 𝕜 n => φ (sw A.val B.val g.val) * nd g := by
        refine (mφ.comp ((measurable_sw _ _).comp ?_)).mul ?_
        · exact measurable_matrix_entries
        · have : Continuous fun g : G 𝕜 n => ‖dt g‖ ^ (dk 𝕜 * n) := by
            have : Continuous (dt : G 𝕜 n → 𝕜) := Continuous.matrix_det Units.continuous_val
            fun_prop
          exact (ENNReal.continuous_ofReal.comp this).measurable
      rw [← lintegral_mul_left_eq_self _ A⁻¹, ← lintegral_mul_right_eq_self _ B⁻¹]
      refine lintegral_congr fun g => ?_
      have : sw A.val B.val (A⁻¹ * (g * B⁻¹)).val = g.val := by
        refine of.injective ?_
        simp only [Units.val_mul]
        show A.val * ((A⁻¹).val * (g.val * (B⁻¹).val)) * B.val = g.val
        simp [Matrix.mul_assoc]
      rw [this]
      simp only [detModulus_mul, detModulus_inv]
      rw [ENNReal.mul_inv (.inl (detModulus_ne_zero _)) (.inl (nd_ne_top _)), mul_assoc]
      congr 1
      ring
    change ∫⁻ g, φ (sw A.val B.val g.val) * nd g ∂μG 𝕜 n = c * ∫⁻ x, φ (sw A.val B.val x) at e1
    rw [e3, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (mul_ne_zero (detModulus_ne_zero _) (detModulus_ne_zero _))), e2] at e1
    have := e1.symm
    rw [mul_right_comm] at this
    exact ((ENNReal.mul_right_inj c0 c1).1 (by rw [this]; ring))
  rw [Measure.map_apply (measurable_sw _ _) hs, Measure.smul_apply, smul_eq_mul]
  have := k _ mi
  rw [lintegral_indicator_one hs] at this
  rw [← this, ← lintegral_indicator_one ((measurable_sw _ _) hs)]
  rfl
theorem pair_tr (x y : Mt 𝕜 n) : ∑ i, x i ⬝ᵥ y i = trace (of x * (of y)ᵀ) := by
  simp [trace, mul_apply, dotProduct]
theorem pairing_sum_dotProduct_mul_left_mul_right (A B : G 𝕜 n) (x y : Mt 𝕜 n) :
    ∑ i, (sw A.val B.val x) i ⬝ᵥ (sw (tr A).val (tr B).val y) i = ∑ i, x i ⬝ᵥ y i := by
  rw [pair_tr, pair_tr, of_sw_eq_mul_mul, of_sw_eq_mul_mul, transpose_mul, transpose_mul]
  have e1 : (tr B).valᵀ = (B⁻¹).val := by ext a c; rfl
  have e2 : (tr A).valᵀ = (A⁻¹).val := by ext a c; rfl
  rw [e1, e2]
  have e3 : B.val * (B⁻¹).val = 1 := by simp
  have e4 : (A⁻¹).val * A.val = 1 := by simp
  calc trace (A.val * of x * B.val * ((B⁻¹).val * ((of y)ᵀ * (A⁻¹).val)))
      = trace (A.val * (of x * (B.val * (B⁻¹).val) * (of y)ᵀ * (A⁻¹).val)) := by simp only [Matrix.mul_assoc]
    _ = trace ((of x * (of y)ᵀ) * ((A⁻¹).val * A.val)) := by
        rw [e3, trace_mul_comm]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [e4, Matrix.mul_one]
theorem ps_cont (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by
  unfold ps
  have : Continuous fun x : 𝕜 => ((dk 𝕜 * RCLike.re x : ℝ) : ℂ) := by
    have := RCLike.continuous_re (K := 𝕜); fun_prop
  fun_prop
theorem ftM_comp_sw (h : LebesgueHaarComparison 𝕜 n) [(μG 𝕜 n).IsMulRightInvariant] (A B : G 𝕜 n) {Θ : Mt 𝕜 n → ℂ} (cΘ : Continuous Θ)
    (b : Bool) (y : Mt 𝕜 n) : matrixFourierTransform b (fun x => Θ (sw A.val B.val x)) y =
      (((nd A * nd B)⁻¹).toReal : ℂ) * matrixFourierTransform b Θ (sw (tr A).val (tr B).val y) := by
  unfold matrixFourierTransform
  set y' := sw (tr A).val (tr B).val y
  let F : Mt 𝕜 n → ℂ := fun z => Θ z * ps b (∑ i, z i ⬝ᵥ y' i)
  have cF : Continuous F := by
    refine cΘ.mul ((ps_cont b).comp ?_)
    unfold dotProduct; fun_prop
  have e : ∫ x : Mt 𝕜 n, Θ (sw A.val B.val x) * ps b (∑ i, x i ⬝ᵥ y i) = ∫ x, F (sw A.val B.val x) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [F, y', pairing_sum_dotProduct_mul_left_mul_right]
  have e2 : ∫ x : Mt 𝕜 n, F (sw A.val B.val x) = ((nd A * nd B)⁻¹).toReal • ∫ x, F x := by
    rw [← integral_map (measurable_sw _ _).aemeasurable cF.aestronglyMeasurable, map_volume_mul_left_mul_right h, integral_smul_measure]
  rw [e, e2]
  simp only [Complex.real_smul, F]
  ring
theorem exists_schwartz_comp_sw (A B : G 𝕜 n) (Θ : SchwartzMatrixSpace 𝕜 n n) : ∃ Θ' : SchwartzMatrixSpace 𝕜 n n, ⇑Θ' = fun x => Θ (sw A.val B.val x) := by
  let L : Mt 𝕜 n ≃ₗ[𝕜] Mt 𝕜 n :=
    { toFun := sw A.val B.val, invFun := sw (A⁻¹).val (B⁻¹).val
      map_add' := fun x y => of.injective <| by
        show A.val * (of x + of y) * B.val = A.val * of x * B.val + A.val * of y * B.val
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => of.injective <| by
        show A.val * (c • of x) * B.val = c • (A.val * of x * B.val)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      left_inv := fun x => of.injective <| by
        show (A⁻¹).val * (A.val * of x * B.val) * (B⁻¹).val = of x
        simp [Matrix.mul_assoc]
      right_inv := fun x => of.injective <| by
        show A.val * ((A⁻¹).val * of x * (B⁻¹).val) * B.val = of x
        simp [Matrix.mul_assoc] }
  exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (L.toContinuousLinearEquiv.restrictScalars ℝ) Θ, rfl⟩
def rw (b : UpperTriangularIndex n → 𝕜) : ℝ≥0 := jac b * (∏ a : Fin n, ‖b ⟨(a, a), le_rfl⟩‖₊ ^ (dk 𝕜 * n))⁻¹
theorem rw_meas : Measurable (rw : (UpperTriangularIndex n → 𝕜) → _) := by
  unfold rw
  exact jac_meas.mul (by fun_prop)
def T (p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜)) : G 𝕜 n := un (sw 1 p.1.1.val (um p.2))
theorem measurable_upperTriangular_mul_compact : Measurable fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => sw 1 p.1.1.val (um p.2) :=
  (continuous_sw₃.comp ((continuous_const.prodMk (val_cont.comp continuous_fst)).prodMk
    (continuous_um₂.comp continuous_snd))).measurable
theorem measurable_iwasawaCoordinateMap : Measurable (T : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) → _) := measurable_un.comp measurable_upperTriangular_mul_compact
theorem ae_diagonal_ne_zero : ∀ᵐ b : UpperTriangularIndex n → 𝕜, ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0 := by
  refine ae_all_iff.2 fun a => ?_
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.pi_hyperplane (fun _ => (volume : Measure 𝕜)) _ _
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def nx (x : Mt 𝕜 n) : ℝ≥0∞ := (ENNReal.ofReal (‖(of x).det‖ ^ (dk 𝕜 * n)))⁻¹
theorem measurable_nx : Measurable (nx : Mt 𝕜 n → _) := by
  have := det_cont (𝕜 := 𝕜) (n := n)
  have c : Continuous fun x : Mt 𝕜 n => ‖(of x).det‖ ^ (dk 𝕜 * n) := by fun_prop
  exact (ENNReal.continuous_ofReal.comp c).measurable.inv
theorem haarDensity_mul_detModulus (g : G 𝕜 n) : nx g.val * nd g = 1 := by
  refine ENNReal.inv_mul_cancel ?_ (nd_ne_top g)
  exact detModulus_ne_zero g
theorem haar_lin (h : LebesgueHaarComparison 𝕜 n) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ φ : G 𝕜 n → ℝ≥0∞, Measurable φ →
    ∫⁻ g, φ g ∂μG 𝕜 n = c * ∫⁻ x : Mt 𝕜 n, φ (un x) * nx x := by
  obtain ⟨c, c0, c1, h⟩ := h
  refine ⟨c, c0, c1, fun φ mφ => ?_⟩
  rw [← h (fun x => φ (un x) * nx x) ((mφ.comp measurable_un).mul measurable_nx)]
  refine lintegral_congr fun g => ?_
  have : un (g.val : Mt 𝕜 n) = g := un_of_symm_val g
  rw [this, mul_assoc, haarDensity_mul_detModulus, mul_one]
theorem nx_sw_um_eq_inv_prod (k : MaximalCompactGL 𝕜 n) {b : UpperTriangularIndex n → 𝕜} (hb : ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0) :
    nx (sw 1 k.1.val (um b)) = (((∏ a : Fin n, ‖b ⟨(a, a), le_rfl⟩‖₊ ^ (dk 𝕜 * n))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have e : (of (sw 1 k.1.val (um b))).det = (∏ a : Fin n, b ⟨(a, a), le_rfl⟩) * k.1.val.det := by
    rw [of_sw_eq_mul_mul, Matrix.one_mul, det_mul, of_um_eq_uM, det_of_isUpperTriangular (blockTriangular_uM b)]
    simp only [uM_apply_diag]
  have nk : ‖k.1.val.det‖ = 1 := by
    have := A.det_K k
    simpa [← coe_nnnorm] using congrArg (fun x : ℝ≥0 => (x : ℝ)) this
  have p0 : (∏ a : Fin n, ‖b ⟨(a, a), le_rfl⟩‖₊ ^ (dk 𝕜 * n)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (nnnorm_ne_zero_iff.2 (hb a))
  rw [nx, e, norm_mul, nk, mul_one, ENNReal.coe_inv p0, norm_prod, ← Finset.prod_pow]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp
theorem measurePreserving_iwasawaCoordinateMap (h : LebesgueHaarComparison 𝕜 n) : ∃ C : ℝ≥0, C ≠ 0 ∧ MeasurePreserving (T (𝕜 := 𝕜) (n := n))
    ((hm _).prod ((volume : Measure (UpperTriangularIndex n → 𝕜)).withDensity fun b => (C * rw b : ℝ≥0))) (μG 𝕜 n) := by
  obtain ⟨c, c0, c1, h⟩ := haar_lin h
  obtain ⟨c2, c20, mp⟩ := measurePreserving_iwasawa iwasawaLebesgueMeasure_holds (volume : Measure (Mt 𝕜 n)) (volume : Measure (UpperTriangularIndex n → 𝕜))
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  lift c to ℝ≥0 using c1
  have mj : Measurable fun b : UpperTriangularIndex n → 𝕜 => ((c2 * jac b : ℝ≥0) : ℝ≥0∞) := (jac_meas.const_mul c2).coe_nnreal_ennreal
  have mr : Measurable fun b : UpperTriangularIndex n → 𝕜 => (((c * c2) * rw b : ℝ≥0) : ℝ≥0∞) := (rw_meas.const_mul _).coe_nnreal_ennreal
  refine ⟨c * c2, mul_ne_zero (by simpa using c0) c20, measurable_iwasawaCoordinateMap, Measure.ext fun s hs => ?_⟩
  have mi : Measurable (s.indicator (1 : G 𝕜 n → ℝ≥0∞)) := measurable_one.indicator hs
  have mF : Measurable fun x : Mt 𝕜 n => s.indicator (1 : G 𝕜 n → ℝ≥0∞) (un x) * nx x := (mi.comp measurable_un).mul measurable_nx
  have mI : Measurable fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => s.indicator (1 : G 𝕜 n → ℝ≥0∞) (T p) := mi.comp measurable_iwasawaCoordinateMap
  have mj2 : Measurable fun z : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => ((c2 * jac z.2 : ℝ≥0) : ℝ≥0∞) := mj.comp measurable_snd
  have mr2 : Measurable fun z : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => (((c * c2) * rw z.2 : ℝ≥0) : ℝ≥0∞) := mr.comp measurable_snd
  have mFP : Measurable fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => s.indicator (1 : G 𝕜 n → ℝ≥0∞) (un (sw 1 p.1.1.val (um p.2))) * nx (sw 1 p.1.1.val (um p.2)) := mF.comp measurable_upperTriangular_mul_compact
  have R : (μG 𝕜 n) s = c * ∫⁻ x : Mt 𝕜 n, s.indicator (1 : G 𝕜 n → ℝ≥0∞) (un x) * nx x := by
    rw [← lintegral_indicator_one hs]; exact h _ mi
  have L : (((hm _).prod ((volume : Measure (UpperTriangularIndex n → 𝕜)).withDensity fun b => (((c * c2) * rw b : ℝ≥0) : ℝ≥0∞))) (T ⁻¹' s)) =
      ∫⁻ p, s.indicator (1 : G 𝕜 n → ℝ≥0∞) (T p) ∂(hm _).prod ((volume : Measure (UpperTriangularIndex n → 𝕜)).withDensity fun b => (((c * c2) * rw b : ℝ≥0) : ℝ≥0∞)) :=
    (lintegral_indicator_one (measurable_iwasawaCoordinateMap hs)).symm
  rw [Measure.map_apply measurable_iwasawaCoordinateMap hs, L, R, ← mp.lintegral_comp mF, prod_withDensity_right mj, prod_withDensity_right mr,
    lintegral_withDensity_eq_lintegral_mul _ mj2 mFP,
    lintegral_withDensity_eq_lintegral_mul _ mr2 mI, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr_ae ?_
  have : ∀ᵐ p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) ∂(hm _).prod volume, ∀ a : Fin n, p.2 ⟨(a, a), le_rfl⟩ ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae ae_diagonal_ne_zero
  filter_upwards [this] with p hp
  simp only [Pi.mul_apply, Function.comp, nx_sw_um_eq_inv_prod p.1 hp, rw, T, ENNReal.coe_mul]
  ring
theorem integral_iwasawa_coords {C : ℝ≥0} (mp : MeasurePreserving (T (𝕜 := 𝕜) (n := n))
    ((hm _).prod ((volume : Measure (UpperTriangularIndex n → 𝕜)).withDensity fun b => (C * rw b : ℝ≥0))) (μG 𝕜 n))
    {h : G 𝕜 n → ℂ} (mh : Measurable h) :
    ∫ x, h x ∂μG 𝕜 n = C * ∫ p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜), (rw p.2 : ℂ) * h (T p) ∂(hm _).prod volume := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have mr : Measurable fun b : UpperTriangularIndex n → 𝕜 => (C * rw b : ℝ≥0) := rw_meas.const_mul _
  have mr2 : Measurable fun z : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => (C * rw z.2 : ℝ≥0) := mr.comp measurable_snd
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mh.aestronglyMeasurable,
    prod_withDensity_right mr.coe_nnreal_ennreal,
    integral_withDensity_eq_integral_smul mr2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [NNReal.smul_def, mul_assoc]
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem qc_inv {χ : 𝕜 → ℂ} (h : IsQuasiCharacter₂ χ) {x : 𝕜} (hx : x ≠ 0) : χ x⁻¹ = (χ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← h.mul x x⁻¹ hx (inv_ne_zero hx), mul_inv_cancel₀ hx, h.one]
theorem qc_prod {χ : 𝕜 → ℂ} (h : IsQuasiCharacter₂ χ) {ι : Type} (S : Finset ι) (x : ι → 𝕜) (hx : ∀ a, x a ≠ 0) :
    χ (∏ a ∈ S, x a) = ∏ a ∈ S, χ (x a) := by
  induction S using Finset.induction_on with
  | empty => simpa using h.one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul _ _ (hx a) (Finset.prod_ne_zero_iff.2 fun b _ => hx b), ih]
theorem ab_zero (x : 𝕜) : ab x 0 = 1 := by simp [ab]
theorem absPow_eq_one_of_norm_eq_one (s : ℂ) {x : 𝕜} (h : ‖x‖ = 1) : ab x s = 1 := by simp [ab, h]
theorem ab_neg {x : 𝕜} (hx : x ≠ 0) (u : ℂ) : ab x (-u) = (ab x u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← ArchimedeanLocalAssembly.ab_add hx, add_neg_cancel, ab_zero]
theorem ab_ne {x : 𝕜} (hx : x ≠ 0) (u : ℂ) : ab x u ≠ 0 := by
  intro h
  have := ArchimedeanLocalAssembly.ab_add hx u (-u)
  rw [add_neg_cancel, ab_zero, h, zero_mul] at this
  exact one_ne_zero this
theorem ab_inv {x : 𝕜} (hx : x ≠ 0) (u : ℂ) : ab x⁻¹ u = ab x (-u) := by
  have h := ArchimedeanLocalAssembly.ab_mul x x⁻¹ u
  rw [mul_inv_cancel₀ hx, ArchimedeanLocalAssembly.ab_one] at h
  rw [ab_neg hx]
  exact eq_inv_of_mul_eq_one_right h.symm
theorem ab_prod {ι : Type} (S : Finset ι) (x : ι → 𝕜) (u : ℂ) : ab (∏ a ∈ S, x a) u = ∏ a ∈ S, ab (x a) u := by
  induction S using Finset.induction_on with
  | empty => simpa using ArchimedeanLocalAssembly.ab_one u
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ArchimedeanLocalAssembly.ab_mul, ih]
theorem ab_nat (x : 𝕜) (m : ℕ) : ab x m = ((‖x‖ ^ (dk 𝕜 * m) : ℝ) : ℂ) := by
  rw [ab, ← Nat.cast_mul, Complex.cpow_natCast]; push_cast; rfl
theorem rw_ab {b : UpperTriangularIndex n → 𝕜} (hb : ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0) :
    ((rw b : ℝ≥0) : ℂ) = ∏ a : Fin n, ab (dU b a) ((a.val : ℂ) - n) := by
  have e (a : Fin n) : ab (dU b a) ((a.val : ℂ) - n) =
      ((‖dU b a‖ ^ (dk 𝕜 * a.val) : ℝ) : ℂ) * (((‖dU b a‖ ^ (dk 𝕜 * n) : ℝ) : ℂ))⁻¹ := by
    have hb' : dU b a ≠ 0 := hb a
    rw [sub_eq_add_neg, ArchimedeanLocalAssembly.ab_add hb', ab_neg hb', ab_nat, ab_nat]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  simp [rw, jac, dU]
theorem characterFamily_add₂ (C : CF 𝕜) (i : C.I) (u v : ℂ) {x : 𝕜} (hx : x ≠ 0) : C.ch i (u + v) x = C.ch i u x * ab x v := by
  rw [C.sh i (u + v) x hx, C.sh i u x hx, ArchimedeanLocalAssembly.ab_add hx, mul_assoc]
theorem rev_cast (a : Fin n) : ((a.rev.val : ℕ) : ℂ) = (n : ℂ) - 1 - a := by
  have : a.val + 1 ≤ n := a.2
  rw [Fin.val_rev, Nat.cast_sub this]; push_cast; ring
theorem wd (C : CF 𝕜) (i j : C.I) (m s : ℂ) (a : Fin n) {x : 𝕜} (hx : x ≠ 0) :
    C.ch i m x⁻¹ * ab x⁻¹ (-rhoB n a) * (C.ch j s x)⁻¹ * ab x ((n + 1) / 2) * ab x ((a.val : ℂ) - n) =
      (C.ch (i + j) (m + s) x)⁻¹ := by
  rw [C.add i j m s x hx, qc_inv (C.qc i m) hx, ab_inv hx, mul_inv]
  have : ab x (- -rhoB n a) * ab x ((n + 1) / 2) * ab x ((a.val : ℂ) - n) = 1 := by
    have e : - -rhoB n a + ((n + 1) / 2 + ((a.val : ℂ) - n)) = 0 := by simp only [rhoB]; ring
    rw [mul_assoc, ← ArchimedeanLocalAssembly.ab_add hx, ← ArchimedeanLocalAssembly.ab_add hx, e, ab_zero]
  linear_combination ((C.ch i m x)⁻¹ * (C.ch j s x)⁻¹) * this
theorem wl (C : CF 𝕜) (i j : C.I) (m s : ℂ) (a : Fin n) {x : 𝕜} (hx : x ≠ 0) :
    C.ch i m x * ab x (-rhoB n a) * C.ch j s x * ab x (((n : ℂ) - 1) / 2) * ab x ((a.rev.val : ℂ) - n) =
      C.ch (i + j) (m + s - 1) x := by
  rw [sub_eq_add_neg (m + s), characterFamily_add₂ C _ _ _ hx, C.add i j m s x hx]
  have : ab x (-rhoB n a) * ab x (((n : ℂ) - 1) / 2) * ab x ((a.rev.val : ℂ) - n) = ab x (-1) := by
    rw [← ArchimedeanLocalAssembly.ab_add hx, ← ArchimedeanLocalAssembly.ab_add hx]
    congr 1
    rw [rev_cast]
    simp only [rhoB]; ring
  linear_combination (C.ch i m x * C.ch j s x) * this
theorem nk (k : MaximalCompactGL 𝕜 n) : ‖dt k.1‖ = 1 := by
  have := A.det_K k
  show ‖k.1.val.det‖ = 1
  rw [← coe_nnnorm, this]; rfl
theorem inv_tri {U : G 𝕜 n} (h : U.val.BlockTriangular id) : (U⁻¹).val.BlockTriangular id := by
  have := U.invertible
  rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h
theorem inv_diag {U : G 𝕜 n} (h : U.val.BlockTriangular id) (a : Fin n) : (U⁻¹).val a a = (U.val a a)⁻¹ := by
  have e : (U.val * (U⁻¹).val) a a = 1 := by simp
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at e
  · exact eq_inv_of_mul_eq_one_right e
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h1 | h1
    · rw [h h1, zero_mul]
    · rw [inv_tri h h1, mul_zero]
  · simp
def UpperTriangularElement (b : UpperTriangularIndex n → 𝕜) : G 𝕜 n := un (um b)
theorem det_upperTriangularMatrix (b : UpperTriangularIndex n → 𝕜) : (of (um b)).det = ∏ a, dU b a := by
  rw [of_um_eq_uM, det_of_isUpperTriangular (blockTriangular_uM b)]
  exact Finset.prod_congr rfl fun a _ => uM_apply_diag b a
theorem val_Ub_eq_uM {b : UpperTriangularIndex n → 𝕜} (hb : ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0) : (UpperTriangularElement b).val = uM b :=
  val_un_of_det_ne_zero (by rw [det_upperTriangularMatrix]; exact Finset.prod_ne_zero_iff.2 fun a _ => hb a)
theorem dt_Ub_eq_prod {b : UpperTriangularIndex n → 𝕜} (hb : ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0) : dt (UpperTriangularElement b) = ∏ a, dU b a := by
  rw [dt, val_Ub_eq_uM hb]; exact det_upperTriangularMatrix b
theorem T_eq {b : UpperTriangularIndex n → 𝕜} (hb : ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0) (k : MaximalCompactGL 𝕜 n) : T (k, b) = UpperTriangularElement b * k.1 := by
  have : sw 1 k.1.val (um b) = ((UpperTriangularElement b * k.1).val : Mt 𝕜 n) := of.injective (by
    rw [of_sw_eq_mul_mul, Matrix.one_mul, of_um_eq_uM, Units.val_mul, val_Ub_eq_uM hb]; rfl)
  show un (sw 1 k.1.val (um b)) = _
  rw [this]
  exact un_of_symm_val (UpperTriangularElement b * k.1)
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem dual_pt (C : CF 𝕜) (i : Fin n → C.I) (μ : Fin n → ℂ) (j : C.I) (s : ℂ) {f : G 𝕜 n → ℂ}
    (hf : IsLowerBorelSection (fun a => C.ch (i a) (μ a)) f) (k : MaximalCompactGL 𝕜 n) {b : UpperTriangularIndex n → 𝕜} (hb : ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0)
    (F : Mt 𝕜 n → ℂ) :
    ((rw b : ℝ≥0) : ℂ) * (F (T (k, b)).val * f (tr (T (k, b))) *
        ((C.ch j s (dt (T (k, b))))⁻¹ * ab (dt (T (k, b))) ((n + 1) / 2))) =
      f (tr k.1) * (C.ch j s (dt k.1))⁻¹ * (F (sw 1 k.1.val (um b)) * ∏ a, (C.ch (i a + j) (μ a + s) (dU b a))⁻¹) := by
  have hd (a : Fin n) : dU b a ≠ 0 := hb a
  have hT := T_eq hb k
  have hV : ((T (k, b)).val : Mt 𝕜 n) = sw 1 k.1.val (um b) := by
    refine of.injective ?_
    rw [hT, of_sw_eq_mul_mul, Matrix.one_mul, of_um_eq_uM, Units.val_mul, val_Ub_eq_uM hb]; rfl
  have hU : (UpperTriangularElement b).val.BlockTriangular id := by rw [val_Ub_eq_uM hb]; exact blockTriangular_uM b
  have h1 : (tr (UpperTriangularElement b)).valᵀ.BlockTriangular id := inv_tri hU
  have h2 (a : Fin n) : (tr (UpperTriangularElement b)).val a a = (dU b a)⁻¹ := by
    rw [SchwartzFiniteDifferences.tr_val, inv_diag hU, val_Ub_eq_uM hb, uM_apply_diag]; rfl
  have key := Finset.prod_congr (s₁ := Finset.univ) rfl fun a (_ : a ∈ Finset.univ) => wd C (i a) j (μ a) s a (hd a)
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib] at key
  have hp : (∏ a, dU b a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hd a
  rw [hV, hT, SchwartzFiniteDifferences.tr_mul, hf.2 _ _ h1, ArchimedeanLocalAssembly.determinant_mul_eq, dt_Ub_eq_prod hb, (C.qc j s).mul _ _ hp (ArchimedeanLocalAssembly.glDet_ne_zero₂ _),
    qc_prod (C.qc j s) _ _ hd, ArchimedeanLocalAssembly.ab_mul, absPow_eq_one_of_norm_eq_one _ (nk k), ab_prod, rw_ab hb, mul_inv]
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [← key]
  ring
theorem dir_pt (C : CF 𝕜) (i : Fin n → C.I) (μ : Fin n → ℂ) (j : C.I) (s : ℂ) {f : G 𝕜 n → ℂ}
    (hf : IsLowerBorelSection (fun a => C.ch (i a) (μ a)) f) (k κ : MaximalCompactGL 𝕜 n) (hκ : κ.1 = SymplecticTransfer.Jn n 𝕜 * tr k.1) {b : UpperTriangularIndex n → 𝕜}
    (hb : ∀ a : Fin n, b ⟨(a, a), le_rfl⟩ ≠ 0) (F : Mt 𝕜 n → ℂ) :
    ((rw b : ℝ≥0) : ℂ) * (F (SymplecticTransfer.Jn n 𝕜 * T (κ, b)).val * f (SymplecticTransfer.Jn n 𝕜 * T (κ, b)) *
        (C.ch j s (dt (SymplecticTransfer.Jn n 𝕜 * T (κ, b))) * ab (dt (SymplecticTransfer.Jn n 𝕜 * T (κ, b))) (((n : ℂ) - 1) / 2))) =
      f (tr k.1) * (C.ch j s (dt k.1))⁻¹ * (F (sw 1 (tr k.1).val (lM b)) *
        ∏ a, C.ch (i a + j) (μ a + s - 1) (dU b a.rev)) := by
  set J := SymplecticTransfer.Jn n 𝕜
  have hd (a : Fin n) : dU b a.rev ≠ 0 := hb a.rev
  set L : G 𝕜 n := J * UpperTriangularElement b * J with hL
  have hT : J * T (κ, b) = L * tr k.1 := by
    rw [T_eq hb κ, hκ, hL]; simp only [mul_assoc]
  have hLv (a c : Fin n) : L.val a c = lM b a c := by
    rw [hL, SchwartzFiniteDifferences.J_conj, val_Ub_eq_uM hb]; rfl
  have hV : ((L * tr k.1).val : Mt 𝕜 n) = sw 1 (tr k.1).val (lM b) := by
    have e : L.val = lM b := by ext a c; exact hLv a c
    show (L * tr k.1).val = (1 : Matrix (Fin n) (Fin n) 𝕜) * lM b * (tr k.1).val
    rw [Matrix.one_mul, Units.val_mul, e]
  have h1 : L.valᵀ.BlockTriangular id := fun a c h => by
    rw [transpose_apply, hLv]
    exact blockTriangular_uM b (Fin.rev_lt_rev.2 h)
  have h2 (a : Fin n) : L.val a a = dU b a.rev := by
    rw [hLv]; exact uM_apply_diag b a.rev
  have hdt : dt L = ∏ a : Fin n, dU b a.rev := by
    have e : dt J * dt J = 1 := by
      rw [← ArchimedeanLocalAssembly.determinant_mul_eq, SymplecticTransfer.Jn_mul_self_eq_one]; simp [dt]
    have e2 : (∏ a : Fin n, dU b a.rev) = ∏ a, dU b a := Equiv.prod_comp Fin.revPerm (dU b)
    rw [hL, ArchimedeanLocalAssembly.determinant_mul_eq, ArchimedeanLocalAssembly.determinant_mul_eq, dt_Ub_eq_prod hb, e2]
    linear_combination (∏ a, dU b a) * e
  have key := Finset.prod_congr (s₁ := Finset.univ) rfl fun a (_ : a ∈ Finset.univ) => wl C (i a) j (μ a) s a (hd a)
  simp only [Finset.prod_mul_distrib] at key
  have hp : (∏ a : Fin n, dU b a.rev) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hd a
  have nt : ‖dt (tr k.1)‖ = 1 := by rw [ArchimedeanLocalAssembly.glDet_invTranspose, norm_inv, nk, inv_one]
  have hr : ((rw b : ℝ≥0) : ℂ) = ∏ a : Fin n, ab (dU b a.rev) ((a.rev.val : ℂ) - n) := by
    rw [rw_ab hb]
    exact (Equiv.prod_comp Fin.revPerm fun a => ab (dU b a) ((a.val : ℂ) - n)).symm
  rw [hT, hV, hf.2 _ _ h1, ArchimedeanLocalAssembly.determinant_mul_eq, hdt, (C.qc j s).mul _ _ hp (ArchimedeanLocalAssembly.glDet_ne_zero₂ _),
    qc_prod (C.qc j s) _ _ hd, ArchimedeanLocalAssembly.ab_mul, absPow_eq_one_of_norm_eq_one _ nt, ab_prod, hr, ArchimedeanLocalAssembly.glDet_invTranspose, qc_inv (C.qc j s) (ArchimedeanLocalAssembly.glDet_ne_zero₂ _)]
  simp only [h2, Finset.prod_mul_distrib]
  rw [← key]
  ring
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem sum_normSq_le (z : Mt 𝕜 n) : qq z ≤ ((n : ℝ) * ‖z‖) ^ 2 := by
  have h : ∀ p : Pos n, ‖z p.1 p.2‖ ^ 2 ≤ ‖z‖ ^ 2 := fun p => by
    gcongr
    exact (norm_le_pi_norm (z p.1) p.2).trans (norm_le_pi_norm z p.1)
  calc qq z = ∑ p : Pos n, ‖z p.1 p.2‖ ^ 2 := rfl
    _ ≤ ∑ p : Pos n, ‖z‖ ^ 2 := Finset.sum_le_sum fun p _ => h p
    _ = _ := by simp [Finset.card_univ]; ring
theorem norm_le_mul_norm_mul_compact {K : G 𝕜 n} (hK : K ∈ MaximalCompactGL 𝕜 n) (y : Mt 𝕜 n) : ‖y‖ ≤ n * ‖sw 1 K.val y‖ := by
  have h1 : (1 : Matrix (Fin n) (Fin n) 𝕜)ᴴ * 1 = 1 := by simp
  have e := qq_sw_of_unitary h1 (Loc.mem_unitaryMaximalCompact.1 hK) y
  have := (norm_sq_le_qq y).trans (e.symm.le.trans (sum_normSq_le _))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
theorem schwartzMatrix_le_inv_one_add_norm_pow (Z : SchwartzMatrixSpace 𝕜 n n) (M : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x, ‖Z x‖ ≤ C₀ * ((1 + ‖x‖) ^ M)⁻¹ := by
  refine ⟨2 ^ M * (Finset.Iic (M, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) Z, by positivity, fun x => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, 0)) le_rfl le_rfl Z x
  rw [norm_iteratedFDeriv_zero] at this
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact this
theorem continuous_sw_one {X : Type} [TopologicalSpace X] {f : X → Matrix (Fin n) (Fin n) 𝕜} {g : X → Mt 𝕜 n} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => sw 1 (f x) (g x) := by
  have hg' : Continuous fun x => (of (g x) : Matrix (Fin n) (Fin n) 𝕜) := hg
  have : Continuous fun x => (1 * of (g x) * f x : Matrix (Fin n) (Fin n) 𝕜) :=
    (continuous_const.matrix_mul hg').matrix_mul hf
  exact this
theorem mul_le_of_le_inv_one_add_pow {Bn Zn Wn b z C₀ Bd : ℝ} {N : ℕ} {M : ℕ} (hb0 : 0 ≤ b) (hz0 : 0 ≤ z) (hC0 : 0 ≤ C₀) (hBn : 0 ≤ Bn) (hBd : Bn ≤ Bd)
    (hZn : Zn ≤ C₀ * ((1 + z) ^ M)⁻¹) (hZ0 : 0 ≤ Zn) (hW : 0 ≤ Wn) (h1 : b ≤ N * z) :
    Bn * (Zn * Wn) ≤ Bd * (C₀ * (1 + N) ^ M) * (((1 + b) ^ M)⁻¹ * Wn) := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 : 1 + b ≤ (1 + N) * (1 + z) := by nlinarith
  have h3 : ((1 + z) ^ M)⁻¹ ≤ (1 + N) ^ M * ((1 + b) ^ M)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_comm (1 + z)]
    exact pow_le_pow_left₀ (by positivity) h2 M
  calc Bn * (Zn * Wn) ≤ Bd * ((C₀ * ((1 + N) ^ M * ((1 + b) ^ M)⁻¹)) * Wn) := by
        have : Zn ≤ C₀ * ((1 + N) ^ M * ((1 + b) ^ M)⁻¹) := hZn.trans (mul_le_mul_of_nonneg_left h3 hC0)
        exact mul_le_mul hBd (mul_le_mul_of_nonneg_right this hW) (by positivity) (hBn.trans hBd)
    _ = _ := by ring
theorem integrable_schwartz_mul_temperedWeight_prod (Z : SchwartzMatrixSpace 𝕜 n n) {ω : (UpperTriangularIndex n → 𝕜) → ℂ} (hω : IsPolynomiallyTemperedWeight ω) (mω : Measurable ω) {P : (UpperTriangularIndex n → 𝕜) → Mt 𝕜 n}
    (cP : Continuous P) (hP : ∀ b, ‖b‖ ≤ ‖P b‖) {κ : MaximalCompactGL 𝕜 n → G 𝕜 n} (cκ : Continuous κ) (hκ : ∀ k, κ k ∈ MaximalCompactGL 𝕜 n)
    {B : MaximalCompactGL 𝕜 n → ℂ} (mB : Measurable B) {Bd : ℝ} (hB : ∀ k, ‖B k‖ ≤ Bd) :
    Integrable (fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => B p.1 * (Z (sw 1 (κ p.1).val (P p.2)) * ω p.2)) ((hm _).prod volume) := by
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  obtain ⟨M, hM⟩ := hω
  obtain ⟨C₀, c0, hC⟩ := schwartzMatrix_le_inv_one_add_norm_pow Z M
  have cv : Continuous fun k : MaximalCompactGL 𝕜 n => ((κ k).val : Matrix (Fin n) (Fin n) 𝕜) := Units.continuous_val.comp cκ
  have cz : Continuous fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => sw 1 (κ p.1).val (P p.2) :=
    continuous_sw_one (cv.comp continuous_fst) (cP.comp continuous_snd)
  have mI : Measurable fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => B p.1 * (Z (sw 1 (κ p.1).val (P p.2)) * ω p.2) :=
    (mB.comp measurable_fst).mul (((Z.continuous.comp cz).measurable).mul (mω.comp measurable_snd))
  have i1 : Integrable (fun p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) => ((1 + ‖p.2‖) ^ M)⁻¹ * ‖ω p.2‖) ((hm _).prod volume) :=
    hM.comp_snd (hm (MaximalCompactGL 𝕜 n))
  refine (i1.const_mul (Bd * (C₀ * (1 + (n : ℝ)) ^ M))).mono' mI.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_inv_one_add_pow (norm_nonneg _) (norm_nonneg _) c0 (norm_nonneg _) (hB _) (hC _) (norm_nonneg _) (norm_nonneg _)
    ((hP p.2).trans (norm_le_mul_norm_mul_compact (hκ p.1) _))
theorem norm_le_norm_lowerTriangularMatrix (b : UpperTriangularIndex n → 𝕜) : ‖b‖ ≤ ‖(of.symm (lM b) : Mt 𝕜 n)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
  have e : b p = (of.symm (lM b) : Mt 𝕜 n) p.1.1.rev p.1.2.rev := by
    show b p = uM b p.1.1.rev.rev p.1.2.rev.rev
    rw [Fin.rev_rev, Fin.rev_rev]
    unfold uM; rw [dif_pos p.2]
  rw [e]
  exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm (of.symm (lM b) : Mt 𝕜 n) _)
theorem norm_le_norm_um (b : UpperTriangularIndex n → 𝕜) : ‖b‖ ≤ ‖um b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
  have e : b p = um b p.1.1 p.1.2 := by
    show b p = uM b p.1.1 p.1.2
    unfold uM; rw [dif_pos p.2]
  rw [e]
  exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm (um b) _)
theorem continuous_lowerTriangularMatrix : Continuous (lM : (UpperTriangularIndex n → 𝕜) → Matrix (Fin n) (Fin n) 𝕜) :=
  continuous_pi fun a => continuous_pi fun c => by
    have := continuous_um₂ (𝕜 := 𝕜) (n := n)
    exact (continuous_apply c.rev).comp ((continuous_apply a.rev).comp this)
theorem exists_measurePreserving_Jn_mul_tr : ∃ e : MaximalCompactGL 𝕜 n ≃ᵐ MaximalCompactGL 𝕜 n, MeasurePreserving e (hm _) (hm _) ∧ ∀ k, (e k).1 = SymplecticTransfer.Jn n 𝕜 * tr k.1 := by
  let τ : MaximalCompactGL 𝕜 n ≃ₜ* MaximalCompactGL 𝕜 n :=
    { toFun k := ⟨_, SchwartzFiniteDifferences.tr_K k.2⟩, invFun k := ⟨_, SchwartzFiniteDifferences.tr_K k.2⟩
      left_inv k := Subtype.ext (G1.tr_tr _), right_inv k := Subtype.ext (G1.tr_tr _)
      map_mul' a b := Subtype.ext (SchwartzFiniteDifferences.tr_mul _ _)
      continuous_toFun := (G1.tr_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (G1.tr_cont.comp continuous_subtype_val).subtype_mk _ }
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  have := hm_isHaarMeasure (MaximalCompactGL 𝕜 n)
  have := τ.isHaarMeasure_map (hm _)
  have := Measure.isProbabilityMeasure_map (μ := hm (MaximalCompactGL 𝕜 n)) τ.continuous.measurable.aemeasurable
  have m1 : MeasurePreserving τ.toHomeomorph.toMeasurableEquiv (hm _) (hm _) :=
    ⟨τ.continuous.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((hm _).map τ) _⟩
  let J : MaximalCompactGL 𝕜 n := ⟨_, SchwartzFiniteDifferences.J_K⟩
  exact ⟨τ.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.mulLeft J),
    (measurePreserving_mul_left (hm _) J).comp m1, fun _ => rfl⟩
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem measurable_absPow₂ (u : ℂ) : Measurable fun x : 𝕜 => ab x u := by
  unfold ab; exact (Complex.measurable_ofReal.comp measurable_norm).pow_const _
theorem continuous_determinant : Continuous (dt : G 𝕜 n → 𝕜) := Continuous.matrix_det Units.continuous_val
theorem measurable_dU (a : Fin n) : Measurable fun b : UpperTriangularIndex n → 𝕜 => dU b a := measurable_pi_apply _
def w1 (C : CF 𝕜) (i : Fin n → C.I) (μ : Fin n → ℂ) (j : C.I) (s : ℂ) (b : UpperTriangularIndex n → 𝕜) : ℂ :=
  ∏ a, (C.ch (i a + j) (μ a + s) (dU b a))⁻¹
def w2 (C : CF 𝕜) (i : Fin n → C.I) (μ : Fin n → ℂ) (j : C.I) (s : ℂ) (b : UpperTriangularIndex n → 𝕜) : ℂ :=
  ∏ a, C.ch (i a + j) (μ a + s - 1) (dU b a.rev)
def DetCharacterTwist (C : CF 𝕜) (j : C.I) (s : ℂ) (f : G 𝕜 n → ℂ) (k : MaximalCompactGL 𝕜 n) : ℂ := f (tr k.1) * (C.ch j s (dt k.1))⁻¹
theorem measurable_zetaWeight (C : CF 𝕜) (i : Fin n → C.I) (μ : Fin n → ℂ) (j : C.I) (s : ℂ) :
    Measurable (w1 C i μ j s : (UpperTriangularIndex n → 𝕜) → ℂ) :=
  Finset.measurable_prod _ fun a _ => ((C.ms _ _).comp (measurable_dU a)).inv
theorem measurable_dualZetaWeight (C : CF 𝕜) (i : Fin n → C.I) (μ : Fin n → ℂ) (j : C.I) (s : ℂ) :
    Measurable (w2 C i μ j s : (UpperTriangularIndex n → 𝕜) → ℂ) :=
  Finset.measurable_prod _ fun a _ => (C.ms _ _).comp (measurable_dU a.rev)
theorem measurable_Bq (C : CF 𝕜) (j : C.I) (s : ℂ) {f : G 𝕜 n → ℂ} (cf : Continuous f) : Measurable (DetCharacterTwist C j s f) :=
  (cf.comp (G1.tr_cont.comp continuous_subtype_val)).measurable.mul
    (((C.ms j s).comp continuous_determinant.measurable).comp measurable_subtype_coe).inv
theorem exists_bound_Bq (C : CF 𝕜) (j : C.I) (s : ℂ) {f : G 𝕜 n → ℂ} (cf : Continuous f) : ∃ Bd : ℝ, ∀ k, ‖DetCharacterTwist C j s f k‖ ≤ Bd := by
  have cB : Continuous fun k : MaximalCompactGL 𝕜 n => f (tr k.1) := cf.comp (G1.tr_cont.comp continuous_subtype_val)
  obtain ⟨Bd, h⟩ := isCompact_univ.exists_bound_of_continuousOn cB.continuousOn
  refine ⟨Bd, fun k => ?_⟩
  rw [DetCharacterTwist, norm_mul, norm_inv, (C.qc j s).un _ (nk k), inv_one, mul_one]
  exact h k (mem_univ _)
theorem detModulus_maximalCompact (k : MaximalCompactGL 𝕜 n) : nd k.1 = 1 := by simp [nd, nk k]
theorem nd_one₂ : nd (1 : G 𝕜 n) = 1 := by simp [nd, dt]
theorem ftM_comp_sw_tr_of_mem_KK (h : LebesgueHaarComparison 𝕜 n) [(μG 𝕜 n).IsMulRightInvariant] (k : MaximalCompactGL 𝕜 n) {Θ Ξ : SchwartzMatrixSpace 𝕜 n n}
    (hΞ : ⇑Ξ = fun x => Θ (sw (1 : G 𝕜 n).val (tr k.1).val x)) (y : Mt 𝕜 n) :
    matrixFourierTransform true Ξ y = matrixFourierTransform true Θ (sw 1 k.1.val y) := by
  have e : nd (tr k.1) = 1 := detModulus_maximalCompact ⟨_, SchwartzFiniteDifferences.tr_K k.2⟩
  rw [hΞ, ftM_comp_sw h 1 (tr k.1) Θ.continuous true y, G1.tr_tr, e, nd_one₂]
  have e1 : tr (1 : G 𝕜 n) = 1 := SchwartzFiniteDifferences.tr_one
  simp [e1]
theorem core (h : LebesgueHaarComparison 𝕜 n) [(μG 𝕜 n).IsMulRightInvariant] (fs : MatrixFourierSchwartz₂) (ti : IteratedTateEquation) (C : CF 𝕜) (i : Fin n → C.I)
    (μ : Fin n → ℂ) (j : C.I) (s : ℂ) {f : G 𝕜 n → ℂ} (hs : ∀ a, 0 < (μ a + s).re ∧ (μ a + s).re < 1)
    (hf : IsLowerBorelSection (fun a => C.ch (i a) (μ a)) f) (Θ : SchwartzMatrixSpace 𝕜 n n) :
    ∫ x, matrixFourierTransform true Θ x.val * f (tr x) * ((C.ch j s (dt x))⁻¹ * ab (dt x) ((n + 1) / 2)) ∂μG 𝕜 n =
      (∏ a, C.gam (i a + j) (μ a + s)) *
        ∫ x, Θ x.val * f x * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG 𝕜 n := by
  obtain ⟨Cc, -, mp⟩ := measurePreserving_iwasawaCoordinateMap h
  obtain ⟨Ft, hFt⟩ := fs 𝕜 n n true Θ
  obtain ⟨e, he, hek⟩ := exists_measurePreserving_Jn_mul_tr (𝕜 := 𝕜) (n := n)
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  obtain ⟨t1, t2, t3⟩ := ti 𝕜 C n (fun a => i a + j) (fun a => μ a + s) hs
  have cf : Continuous f := hf.1
  have hFt' (y) : matrixFourierTransform true Θ y = Ft y := by rw [hFt]
  obtain ⟨Bd, hB⟩ := exists_bound_Bq C j s cf
  have ae2 : ∀ᵐ p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜) ∂(hm _).prod volume, ∀ a : Fin n, p.2 ⟨(a, a), le_rfl⟩ ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae ae_diagonal_ne_zero
  have cdt : Measurable fun x : G 𝕜 n => dt x := continuous_determinant.measurable
  have mh1 : Measurable fun x : G 𝕜 n => Ft x.val * f (tr x) * ((C.ch j s (dt x))⁻¹ * ab (dt x) ((n + 1) / 2)) :=
    ((Ft.continuous.measurable.comp measurable_matrix_entries).mul (cf.comp G1.tr_cont).measurable).mul
      (((C.ms j s).comp cdt).inv.mul ((measurable_absPow₂ _).comp cdt))
  have mh2 : Measurable fun x : G 𝕜 n => Θ x.val * f x * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) :=
    ((Θ.continuous.measurable.comp measurable_matrix_entries).mul cf.measurable).mul
      (((C.ms j s).comp cdt).mul ((measurable_absPow₂ _).comp cdt))
  have D : ∫ x, matrixFourierTransform true Θ x.val * f (tr x) * ((C.ch j s (dt x))⁻¹ * ab (dt x) ((n + 1) / 2)) ∂μG 𝕜 n =
      Cc * ∫ p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜), DetCharacterTwist C j s f p.1 * (Ft (sw 1 p.1.1.val (um p.2)) * w1 C i μ j s p.2) ∂(hm _).prod volume := by
    rw [← hFt]
    refine (integral_iwasawa_coords mp mh1).trans ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae2] with p hp
    exact dual_pt C i μ j s hf p.1 hp Ft
  have Dr : ∫ x, Θ x.val * f x * (C.ch j s (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG 𝕜 n =
      Cc * ∫ p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜), DetCharacterTwist C j s f p.1 * (Θ (sw 1 (tr p.1.1).val (lM p.2)) * w2 C i μ j s p.2) ∂(hm _).prod volume := by
    refine (integral_mul_left_eq_self _ (SymplecticTransfer.Jn n 𝕜)).symm.trans ((integral_iwasawa_coords mp (mh2.comp (measurable_const_mul (SymplecticTransfer.Jn n 𝕜)))).trans ?_)
    congr 1
    have mpe : MeasurePreserving (Prod.map e id) ((hm _).prod (volume : Measure (UpperTriangularIndex n → 𝕜))) ((hm _).prod volume) :=
      he.prod (.id _)
    refine (mpe.integral_comp (e.prodCongr (MeasurableEquiv.refl _)).measurableEmbedding _).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ae2] with p hp
    exact dir_pt C i μ j s hf p.1 (e p.1) (hek _) hp Θ
  have i1 := integrable_schwartz_mul_temperedWeight_prod Ft (ω := w1 C i μ j s) t1 (measurable_zetaWeight C i μ j s) continuous_um₂ norm_le_norm_um (κ := Subtype.val)
    continuous_subtype_val (fun k => k.2) (measurable_Bq C j s cf) hB
  have i2 := integrable_schwartz_mul_temperedWeight_prod Θ (ω := w2 C i μ j s) t2 (measurable_dualZetaWeight C i μ j s) (P := fun b => of.symm (lM b)) continuous_lowerTriangularMatrix norm_le_norm_lowerTriangularMatrix
    (κ := fun k => tr k.1) (G1.tr_cont.comp continuous_subtype_val) (fun k => SchwartzFiniteDifferences.tr_K k.2) (measurable_Bq C j s cf) hB
  have ti1 (k : MaximalCompactGL 𝕜 n) : ∫ b, DetCharacterTwist C j s f k * (Ft (sw 1 k.1.val (um b)) * w1 C i μ j s b) =
      (∏ a, C.gam (i a + j) (μ a + s)) * ∫ b, DetCharacterTwist C j s f k * (Θ (sw 1 (tr k.1).val (lM b)) * w2 C i μ j s b) := by
    obtain ⟨Ξ, hΞ⟩ := exists_schwartz_comp_sw 1 (tr k.1) Θ
    have a1 : ∫ b, Ft (sw 1 k.1.val (um b)) * w1 C i μ j s b =
        ∫ b : UpperTriangularIndex n → 𝕜, matrixFourierTransform true Ξ (uM b) * ∏ a, (C.ch (i a + j) (μ a + s) (dU b a))⁻¹ :=
      integral_congr_ae (.of_forall fun b => by
        show _ = matrixFourierTransform true Ξ (um b) * w1 C i μ j s b
        rw [ftM_comp_sw_tr_of_mem_KK h k hΞ, hFt'])
    have a2 : ∫ b : UpperTriangularIndex n → 𝕜, Ξ (lM b) * ∏ a, C.ch (i a + j) (μ a + s - 1) (dU b (Fin.rev a)) =
        ∫ b, Θ (sw 1 (tr k.1).val (lM b)) * w2 C i μ j s b :=
      integral_congr_ae (.of_forall fun b => by
        have e2 : Ξ (lM b) = Θ (sw (1 : G 𝕜 n).val (tr k.1).val (lM b)) := congrFun hΞ _
        show Ξ (lM b) * w2 C i μ j s b = _
        rw [e2]; rfl)
    have e1 := t3 Ξ
    rw [integral_const_mul, integral_const_mul, a1, e1, a2]
    ring
  have E2 : ∫ p : MaximalCompactGL 𝕜 n × (UpperTriangularIndex n → 𝕜), DetCharacterTwist C j s f p.1 * (Θ (sw 1 (tr p.1.1).val (lM p.2)) * w2 C i μ j s p.2) ∂(hm _).prod volume =
      ∫ k : MaximalCompactGL 𝕜 n, (∫ b : UpperTriangularIndex n → 𝕜, DetCharacterTwist C j s f k * (Θ (sw 1 (tr k.1).val (lM b)) * w2 C i μ j s b)) ∂hm _ := integral_prod _ i2
  rw [D, Dr, integral_prod _ i1, E2]
  simp only [ti1]
  rw [integral_const_mul]
  ring
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem inv_detModulus_eq_absPow (g : G 𝕜 n) : (((nd g)⁻¹).toReal : ℂ) = ab (dt g) (-(n : ℂ)) := by
  have h0 : dt g ≠ 0 := g.det_ne_zero
  have p : 0 < ‖dt g‖ ^ (dk 𝕜 * n) := pow_pos (norm_pos_iff.2 h0) _
  rw [ab_neg h0, ab_nat, ENNReal.toReal_inv, nd, ENNReal.toReal_ofReal p.le]
  push_cast; rfl
theorem determinant_inv (g : G 𝕜 n) : dt g⁻¹ = (dt g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ArchimedeanLocalAssembly.determinant_mul_eq, inv_mul_cancel]; simp [dt]
theorem sw1 (A x : G 𝕜 n) : (sw A.val 1 x.val : Mt 𝕜 n) = (A * x).val := by
  show A.val * x.val * (1 : Matrix (Fin n) (Fin n) 𝕜) = (A * x).val
  rw [Matrix.mul_one, Units.val_mul]
theorem fg_g (h : LebesgueHaarComparison 𝕜 n) [(μG 𝕜 n).IsMulRightInvariant] {χ : 𝕜 → ℂ} (hχ : IsQuasiCharacter₂ χ) {c : ℂ} {f : G 𝕜 n → ℂ}
    (H : ∀ Θ : SchwartzMatrixSpace 𝕜 n n, ∫ x, matrixFourierTransform true Θ x.val * f (tr x) * ((χ (dt x))⁻¹ * ab (dt x) ((n + 1) / 2)) ∂μG 𝕜 n =
      c * ∫ x, Θ x.val * f x * (χ (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG 𝕜 n) : GodementJacquetEquation χ c f := by
  intro g Θ
  obtain ⟨Θ', hΘ⟩ := exists_schwartz_comp_sw g⁻¹ 1 Θ
  have e0 := H Θ'
  have g0 : dt g ≠ 0 := g.det_ne_zero
  set u := tr g⁻¹ with hu
  have e1 (x : G 𝕜 n) : matrixFourierTransform true Θ' x.val = ab (dt g) (n : ℂ) * matrixFourierTransform true Θ (u * x).val := by
    have := ftM_comp_sw h g⁻¹ 1 Θ.continuous true x.val
    rw [← hΘ, nd_one₂, mul_one, detModulus_inv, inv_inv, SchwartzFiniteDifferences.tr_one] at this
    rw [this, ← sw1, ← hu]
    have e3 : (((nd g).toReal : ℝ) : ℂ) = ab (dt g) (n : ℂ) := by
      rw [ab_nat, nd, ENNReal.toReal_ofReal (by positivity)]
    rw [e3]; rfl
  have a1 (x : G 𝕜 n) : g * tr (u * x) = tr x := by
    rw [SchwartzFiniteDifferences.tr_mul, hu, G1.tr_tr, mul_inv_cancel_left]
  have a2 (x : G 𝕜 n) : dt (u * x) = dt g * dt x := by
    rw [ArchimedeanLocalAssembly.determinant_mul_eq, hu, ArchimedeanLocalAssembly.glDet_invTranspose, determinant_inv, inv_inv]
  set κ := (χ (dt g))⁻¹ * ab (dt g) (-(((n : ℂ) - 1) / 2)) with hκ
  have hab : ab (dt g) (((n : ℂ) + 1) / 2) = ab (dt g) (-(((n : ℂ) - 1) / 2)) * ab (dt g) (n : ℂ) := by
    rw [← ArchimedeanLocalAssembly.ab_add g0]; congr 1; ring
  have L : ∫ x, matrixFourierTransform true Θ x.val * f (g * tr x) * ((χ (dt x))⁻¹ * ab (dt x) ((n + 1) / 2)) ∂μG 𝕜 n =
      κ * ∫ x, matrixFourierTransform true Θ' x.val * f (tr x) * ((χ (dt x))⁻¹ * ab (dt x) ((n + 1) / 2)) ∂μG 𝕜 n := by
    rw [← integral_const_mul]
    refine (integral_mul_left_eq_self _ u).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    show matrixFourierTransform true Θ (u * x).val * f (g * tr (u * x)) * ((χ (dt (u * x)))⁻¹ * ab (dt (u * x)) ((n + 1) / 2)) = _
    beta_reduce
    rw [a1, a2, hχ.mul _ _ g0 (ArchimedeanLocalAssembly.glDet_ne_zero₂ x), ArchimedeanLocalAssembly.ab_mul, e1, hκ, mul_inv, hab]
    ring
  have R : ∫ x, Θ x.val * f (g * x) * (χ (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG 𝕜 n =
      κ * ∫ x, Θ' x.val * f x * (χ (dt x) * ab (dt x) (((n : ℂ) - 1) / 2)) ∂μG 𝕜 n := by
    rw [← integral_const_mul]
    refine (integral_mul_left_eq_self _ g⁻¹).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    show Θ (g⁻¹ * x).val * f (g * (g⁻¹ * x)) * (χ (dt (g⁻¹ * x)) * ab (dt (g⁻¹ * x)) (((n : ℂ) - 1) / 2)) = _
    have e2 : Θ' x.val = Θ (g⁻¹ * x).val := by
      rw [hΘ]
      show Θ (sw (g⁻¹).val 1 x.val) = _
      rw [sw1]
    beta_reduce
    rw [mul_inv_cancel_left, ArchimedeanLocalAssembly.determinant_mul_eq, determinant_inv, hχ.mul _ _ (inv_ne_zero g0) (ArchimedeanLocalAssembly.glDet_ne_zero₂ x), qc_inv hχ g0, ArchimedeanLocalAssembly.ab_mul,
      ab_inv g0, e2, hκ]
    ring
  rw [L, R, e0, mul_left_comm]
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa.R
namespace ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
theorem red : Red := by
  intro iw fs ti 𝕜 _ C n i μ j s f hs hf
  obtain ⟨-, -, ⟨c, c0, c1, hc⟩, hR, -⟩ := iw 𝕜 n
  have h : R.LebesgueHaarComparison 𝕜 n := ⟨c, c0, c1, hc⟩
  exact R.fg_g h (C.qc j s) fun Θ => R.core h fs ti C i μ j s hs hf Θ
end ArchimedeanWhittakerTheory.GodementSections.MatrixFourierIwasawa
end
end
section
namespace ArchimedeanWhittakerTheory.GodementSections
theorem fgs : IwasawaMeasureFormula → GodementJacquetStripSections := fun h => MatrixFourierIwasawa.red h MatrixFourierIwasawa.fs MatrixFourierIwasawa.ti
end ArchimedeanWhittakerTheory.GodementSections
end
