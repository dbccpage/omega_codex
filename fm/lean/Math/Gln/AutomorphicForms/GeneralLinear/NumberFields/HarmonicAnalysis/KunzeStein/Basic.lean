import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Steps
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K

scoped instance (priority := high) scG : SecondCountableTopology (GL (Fin n) K) := inferInstance
scoped instance (priority := high) lcG : LocallyCompactSpace (GL (Fin n) K) := inferInstance
scoped instance (priority := high) omG : OpensMeasurableSpace (GL (Fin n) K) := inferInstance
scoped instance (priority := high) mmG : MeasurableMul₂ (GL (Fin n) K) := inferInstance
scoped instance (priority := high) measurableMulGeneralLinear : MeasurableMul (GL (Fin n) K) := inferInstance
scoped instance (priority := high) miG : MeasurableInv (GL (Fin n) K) := inferInstance
scoped instance (priority := high) bS : BorelSpace (SL n K) := ⟨rfl⟩
scoped instance (priority := high) scS : SecondCountableTopology (SL n K) := TopologicalSpace.Subtype.secondCountableTopology _
theorem sl_closed : IsClosed (SL n K : Set (GL (Fin n) K)) := GeneralLinearForms.GodementJacquet.SpecialLinearClosed.sl_closed
scoped instance (priority := high) lcS : LocallyCompactSpace (SL n K) := sl_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
scoped instance (priority := high) omS : OpensMeasurableSpace (SL n K) := inferInstance
scoped instance (priority := high) mmS : MeasurableMul₂ (SL n K) := inferInstance
scoped instance (priority := high) measurableMul_SL : MeasurableMul (SL n K) := inferInstance
scoped instance (priority := high) miS : MeasurableInv (SL n K) := inferInstance
theorem meas_val : Measurable (Subtype.val : SL n K → GL (Fin n) K) := continuous_subtype_val.measurable

theorem measurable_modulus₂ : Measurable (md d : K → ℝ≥0∞) := measurable_enorm.pow_const d
theorem modulus_mul₃ (s t : K) : md d (s * t) = md d s * md d t := by simp only [md, enorm_mul, mul_pow]
theorem modulus_one₂ : md d (1 : K) = 1 := by simp [md]
theorem modulus_neg (t : K) : md d (-t) = md d t := by simp [md]
theorem md_apply_ne_top (t : K) : md d t ≠ ∞ := ENNReal.pow_ne_top enorm_ne_top
theorem md_ne_zero_of_ne_zero {t : K} (h : t ≠ 0) : md d t ≠ 0 := pow_ne_zero _ (by simpa using h)
theorem modulus_inv {t : K} (h : t ≠ 0) : md d t⁻¹ = (md d t)⁻¹ := by simp only [md, enorm_inv h, ENNReal.inv_pow]
theorem md_eq_ofReal_norm_pow (t : K) : md d t = ENNReal.ofReal (‖t‖ ^ d) := by
  rw [md, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
theorem modulus_prod₂ {ι : Type} (s : Finset ι) (t : ι → K) : md d (∏ i ∈ s, t i) = ∏ i ∈ s, md d (t i) := by
  induction s using Finset.induction_on with
  | empty => simp [md]
  | insert a s h ih => rw [Finset.prod_insert h, Finset.prod_insert h, modulus_mul₃, ih]
theorem scal (L : LF τ d Kp) {a : K} (h : a ≠ 0) : τ.map (a * ·) = (md d a)⁻¹ • τ := by
  rw [L.scal a h, md_eq_ofReal_norm_pow, ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.2 h) _)]
theorem lint_scal (L : LF τ d Kp) {a : K} (h : a ≠ 0) {f : K → ℝ≥0∞} (hf : Measurable f) : ∫⁻ t, f (a * t) ∂τ = (md d a)⁻¹ * ∫⁻ t, f t ∂τ := by
  rw [← lintegral_map hf (measurable_const_mul a), scal L h, lintegral_smul_measure, smul_eq_mul]
theorem ae_ne (L : LF τ d Kp) (a : K) : ∀ᵐ t ∂τ, t ≠ a := by
  have := L.haar
  have : τ {a} = 0 := by rw [← L.null, Measure.addHaar_singleton]
  simpa [ae_iff] using this
theorem sig (L : LF τ d Kp) : SigmaFinite τ := by have := L.haar; infer_instance
theorem sigmaFinite_mulHaar (L : LF τ d Kp) : SigmaFinite (dm τ d) := by
  have := sig L
  exact SigmaFinite.withDensity_of_ne_top ((ae_ne L 0).mono fun t h => ENNReal.inv_ne_top.2 (md_ne_zero_of_ne_zero h))
theorem ae_mulHaar_ne_zero (L : LF τ d Kp) : ∀ᵐ t ∂dm τ d, t ≠ 0 := (withDensity_absolutelyContinuous _ _).ae_le (ae_ne L 0)
theorem lintegral_mulHaar {f : K → ℝ≥0∞} (hf : Measurable f) : ∫⁻ t, f t ∂dm τ d = ∫⁻ t, (md d t)⁻¹ * f t ∂τ :=
  lintegral_withDensity_eq_lintegral_mul _ measurable_modulus₂.inv hf

theorem gl_val {x : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : x.det ≠ 0) : (gl n x).val = x := by
  have : IsUnit x := (isUnit_iff_isUnit_det x).2 (Ne.isUnit h)
  rw [gl, dif_pos this]; rfl
theorem gl_coe (g : 𝔾) : gl n g.val = g := by rw [gl, dif_pos g.isUnit]; simp
theorem gl_eq {x : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {g : 𝔾} (h : g.val = x) : gl n x = g := h ▸ gl_coe g
theorem gl_diagonal_eq (t : Fin (n + 1) → Kˣ) : gl n (diagonal fun i => (t i).val) = dg t := gl_eq rfl
theorem meas_ent (a b : Fin n) : Measurable fun g : GL (Fin n) K => g.val a b :=
  (Units.continuous_val.matrix_elem a b).measurable
theorem meas_of {X : Type} [MeasurableSpace X] {u : X → GL (Fin n) K} (h : ∀ a b, Measurable fun x => (u x).val a b) : Measurable u :=
  GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.emb.measurableEmbedding.measurable_comp_iff.1 (measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => h a b)
theorem meas_gl {X : Type} [MeasurableSpace X] {u : X → Matrix (Fin (n + 1)) (Fin (n + 1)) K} (h : ∀ a b, Measurable fun x => u x a b) : Measurable fun x => gl n (u x) := by
  refine meas_of fun a b => ?_
  have hd : Measurable fun x => (u x).det := by
    simp only [det_apply']; fun_prop
  have : (fun x => (gl n (u x)).val a b) = fun x => if (u x).det = 0 then (1 : Matrix _ _ K) a b else u x a b := by
    funext x
    split_ifs with h0
    · rw [gl, dif_neg (by rw [isUnit_iff_isUnit_det, h0]; exact not_isUnit_zero)]; rfl
    · rw [gl_val h0]
  rw [this]
  exact Measurable.ite (hd (measurableSet_singleton 0)) measurable_const (h a b)
theorem um_apply_eq_dite (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K) (a b : Fin (n + 1)) :
    um n x a b = if h : a < b then x ⟨(a, b), h⟩ else if a = b then 1 else 0 := by
  simp only [um, Matrix.add_apply, one_apply, of_apply]
  split_ifs with h1 h2 <;> first | exact absurd h1 h2.ne | simp
theorem det_upperUnitriangular₂ (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K) : (um n x).det = 1 := by
  rw [det_of_upperTriangular (fun a b (h : b < a) => by rw [um_apply_eq_dite, dif_neg (not_lt.2 (le_of_lt h)), if_neg (ne_of_gt h)])]
  simp [um_apply_eq_dite]
theorem val_gl_upperUnitriangular (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K) : (gl n (um n x)).val = um n x := gl_val (by simp [det_upperUnitriangular₂])
theorem val_gl_upperUnitriangular_transpose (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K) : (gl n (um n x)ᵀ).val = (um n x)ᵀ := gl_val (by simp [det_upperUnitriangular₂])
theorem unipotent_gl_upperUnitriangular (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K) : Uni (gl n (um n x)) := fun a b h => by
  rw [val_gl_upperUnitriangular, um_apply_eq_dite, dif_neg (not_lt.2 h)]
theorem gl_um_eq_self_of_uni {y : 𝔾} (h : Uni y) : gl n (um n fun p => y.val p.1.1 p.1.2) = y := gl_eq (by
  ext a b; rw [um_apply_eq_dite]; split_ifs with h1 h2
  · rfl
  · rw [h a b h2.ge, if_pos h2]
  · rw [h a b (not_lt.1 h1), if_neg h2])
theorem measurable_um (a b : Fin (n + 1)) : Measurable fun x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K => um n x a b := by
  simp only [um_apply_eq_dite]; split_ifs <;> fun_prop
theorem meas_y : Measurable fun x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K => gl n (um n x) := meas_gl measurable_um
theorem meas_v : Measurable fun x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → K => gl n (um n x)ᵀ := meas_gl fun a b => measurable_um b a
theorem meas_a : Measurable fun t : Fin (n + 1) → K => gl n (diagonal t) := meas_gl fun a b => by
  simp only [diagonal_apply]; split_ifs <;> fun_prop
theorem meas_cons : Measurable fun t : Fin n → K => (Fin.cons (∏ i, t i)⁻¹ t : Fin (n + 1) → K) :=
  measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
theorem meas_a1 : Measurable fun t : Fin n → K => gl n (diagonal (Fin.cons (∏ i, t i)⁻¹ t)) := meas_a.comp meas_cons
theorem measurable_gl_transvection (a b : Fin (n + 1)) : Measurable fun t : K => gl n (transvection a b t) := meas_gl fun i j => by
  simp only [transvection, Matrix.add_apply, single_apply]; split_ifs <;> fun_prop
theorem val_gl_transvection {a b : Fin (n + 1)} (h : a ≠ b) (t : K) : (gl n (transvection a b t)).val = transvection a b t := gl_val (by simp [det_transvection_of_ne a b h])
theorem gl_transvection_add {a b : Fin (n + 1)} (h : a ≠ b) (s t : K) : gl n (transvection a b (s + t)) = gl n (transvection a b s) * gl n (transvection a b t) :=
  gl_eq (by rw [Units.val_mul, val_gl_transvection h, val_gl_transvection h, transvection_mul_transvection_same a b h])
theorem gl_perm (σ : Equiv.Perm (Fin (n + 1))) : (gl n (σ.permMatrix K)).val = σ.permMatrix K := gl_val (by
  rw [det_permutation]; rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h])
theorem sFinite_dy (L : LF τ d Kp) : SFinite (dy τ n) := by have := sig L; unfold dy; infer_instance
theorem sFinite_dv (L : LF τ d Kp) : SFinite (dv τ n) := by have := sig L; unfold dv; infer_instance
theorem sFinite_da (L : LF τ d Kp) : SFinite (da τ d n) := by have := sigmaFinite_mulHaar L; unfold da; infer_instance
theorem sFinite_unimodularTorusMeasure (L : LF τ d Kp) : SFinite (da1 τ d n) := by have := sigmaFinite_mulHaar L; unfold da1; infer_instance
theorem lintegral_upperUnipotentMeasure {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f y ∂dy τ n = ∫⁻ x, f (gl n (um n x)) ∂Measure.pi fun _ => τ := lintegral_map hf meas_y
theorem lintegral_lowerUnipotentMeasure {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f y ∂dv τ n = ∫⁻ x, f (gl n (um n x)ᵀ) ∂Measure.pi fun _ => τ := lintegral_map hf meas_v
theorem lintegral_torusMeasure {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f y ∂da τ d n = ∫⁻ t, f (gl n (diagonal t)) ∂Measure.pi fun _ => dm τ d := lintegral_map hf meas_a
theorem lintegral_unimodularTorusMeasure {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂da1 τ d n = ∫⁻ t : Fin n → K, f (gl n (diagonal (Fin.cons (∏ i, t i)⁻¹ t))) ∂Measure.pi fun _ => dm τ d := lintegral_map hf meas_a1
theorem ae_pi (L : LF τ d Kp) {ι : Type} [Fintype ι] : ∀ᵐ t ∂Measure.pi fun _ : ι => dm τ d, ∀ i, t i ≠ 0 := by
  have := sigmaFinite_mulHaar L
  exact ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => dm τ d) (i := i)).eventually (ae_mulHaar_ne_zero L)
theorem uni_meas : MeasurableSet {y : 𝔾 | Uni y} := by
  simp only [Uni, Set.setOf_forall]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => meas_ent a b (measurableSet_singleton _)
theorem ae_uni : ∀ᵐ y ∂dy τ n, Uni y := (ae_map_iff meas_y.aemeasurable uni_meas).2 (.of_forall unipotent_gl_upperUnitriangular)
theorem meas_det : Measurable fun g : GL (Fin n) K => g.val.det := Units.continuous_val.matrix_det.measurable
theorem ae_det_y : ∀ᵐ y ∂dy τ n, y.val.det = 1 :=
  (ae_map_iff meas_y.aemeasurable (meas_det (measurableSet_singleton 1))).2 (.of_forall fun x => by simp [val_gl_upperUnitriangular, det_upperUnitriangular₂])
theorem ae_det_v : ∀ᵐ y ∂dv τ n, y.val.det = 1 :=
  (ae_map_iff meas_v.aemeasurable (meas_det (measurableSet_singleton 1))).2 (.of_forall fun x => by simp [val_gl_upperUnitriangular_transpose, det_upperUnitriangular₂])
theorem R_meas (L : LF τ d Kp) (i : Fin n) (s : ℝ) {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) : Measurable (R τ d n i s f) := by
  have := sig L
  exact Measurable.lintegral_prod_right (f := fun (g : 𝔾) (t : K) => f (g * gl n (transvection i.succ i.castSucc t)) * md d t ^ (s - 1))
    ((hf.comp (measurable_fst.mul ((measurable_gl_transvection _ _).comp measurable_snd))).mul ((measurable_modulus₂.comp measurable_snd).pow_const _))
end GeneralLinearForms.KunzeStein
