import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
section
open Matrix MeasureTheory Set
open scoped ENNReal NNReal Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.Z
variable {n : ℕ}
section
variable {k : Type} [Field k]
def lm (A : Matrix (Fin n) (Fin n) k) : (Fin n → Fin n → k) →ₗ[k] (Fin n → Fin n → k) where
  toFun x := of.symm (A * of x)
  map_add' x y := by
    show of.symm (A * (of x + of y)) = _
    rw [Matrix.mul_add]; rfl
  map_smul' c x := by
    show of.symm (A * (c • of x)) = _
    rw [Matrix.mul_smul]; rfl
theorem det_lm (A : Matrix (Fin n) (Fin n) k) : LinearMap.det (lm A) = A.det ^ n := by
  let e : (Fin n × Fin n → k) ≃ₗ[k] (Fin n → Fin n → k) := LinearEquiv.curry k k (Fin n) (Fin n)
  have h : lm A = (e : _ →ₗ[k] _) ∘ₗ Matrix.toLin' (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) k)) ∘ₗ (e.symm : _ →ₗ[k] _) := by
    refine LinearMap.ext fun x => ?_
    funext a b
    simp [lm, e, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply]
  rw [h, LinearMap.det_conj, LinearMap.det_toLin', det_kronecker]
  simp
end
theorem map_volume_real_matrix_mul_left (A : GL (Fin n) ℝ) : (volume : Measure (Mt ℝ n)).map (sw A.val 1) =
    ENNReal.ofReal (‖A.val.det‖ ^ n)⁻¹ • volume := by
  have d0 : A.val.det ≠ 0 := A.det_ne_zero
  have hd : LinearMap.det (lm A.val) ≠ 0 := by rw [det_lm]; exact pow_ne_zero _ d0
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Mt ℝ n)) hd
  have e : sw A.val 1 = ⇑(lm A.val) := funext fun x => by simp [sw, lm]
  rw [e, this, det_lm, abs_inv, abs_pow, Real.norm_eq_abs]
theorem map_volume_complex_matrix_mul_left (A : GL (Fin n) ℂ) : (volume : Measure (Mt ℂ n)).map (sw A.val 1) =
    ENNReal.ofReal (‖A.val.det‖ ^ (2 * n))⁻¹ • volume := by
  have d0 : A.val.det ≠ 0 := A.det_ne_zero
  have dd : LinearMap.det ((lm A.val).restrictScalars ℝ) = ‖A.val.det‖ ^ (2 * n) := by
    rw [LinearMap.det_restrictScalars, det_lm, map_pow, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, pow_mul]
  have hd : LinearMap.det ((lm A.val).restrictScalars ℝ) ≠ 0 := by
    rw [dd]; exact pow_ne_zero _ (norm_ne_zero_iff.2 d0)
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Mt ℂ n)) hd
  have e : sw A.val 1 = ⇑((lm A.val).restrictScalars ℝ) := funext fun x => by simp [sw, lm]
  rw [e, this, dd, abs_inv, abs_of_nonneg (by positivity)]
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
section
open Matrix MeasureTheory Set Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
open LocalHarmonicAnalysis.Lr.Z
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section loc
variable {𝕜 : Type} [RCLike 𝕜]
def vL (g : GL (Fin n) 𝕜) : Mt 𝕜 n := of.symm g.val
theorem continuous_vL : Continuous (vL : GL (Fin n) 𝕜 → Mt 𝕜 n) := by
  have h : Continuous fun g : GL (Fin n) 𝕜 => g.val := Units.continuous_val
  exact h
theorem vL_un_of_det_ne_zero {x : Mt 𝕜 n} (h : (of x).det ≠ 0) : vL (un x) = x := by rw [vL, val_un_of_det_ne_zero h]; rfl
theorem det_generalLinear_entries_ne_zero (g : GL (Fin n) 𝕜) : (of (vL g)).det ≠ 0 := g.det_ne_zero
theorem isOpenEmbedding_vL : IsOpenEmbedding (vL : GL (Fin n) 𝕜 → Mt 𝕜 n) := by
  let h : GL (Fin n) 𝕜 ≃ₜ {x : Mt 𝕜 n // (of x).det ≠ 0} :=
    { toFun := fun g => ⟨vL g, det_generalLinear_entries_ne_zero g⟩
      invFun := fun x => un x.1
      left_inv := fun g => un_of_symm_val g
      right_inv := fun x => Subtype.ext (vL_un_of_det_ne_zero x.2)
      continuous_toFun := continuous_vL.subtype_mk _
      continuous_invFun := continuousOn_iff_continuous_domRestrict.1 continuousOn_un }
  exact (det_open (𝕜 := 𝕜) (n := n)).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
theorem continuous_matrix_mul_left_entries (a : Matrix (Fin n) (Fin n) 𝕜) : Continuous (sw a 1 : Mt 𝕜 n → Mt 𝕜 n) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
theorem nrm_cont : Continuous fun g : GL (Fin n) 𝕜 => ‖g.val.det‖ := by
  have h : Continuous fun g : GL (Fin n) 𝕜 => g.val := Units.continuous_val
  exact h.matrix_det.norm
end loc
theorem pi_emb {ι X Y : Type} [Finite ι] [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (h : IsOpenEmbedding f) :
    IsOpenEmbedding fun (x : ι → X) i => f (x i) :=
  .of_continuous_injective_isOpenMap (Continuous.piMap fun _ => h.continuous) (Function.Injective.piMap fun _ => h.injective)
    (IsOpenMap.piMap (fun _ => h.isOpenMap) (by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot))
def archimedeanMatrixOf (g : ArchimedeanGL₃ K n) : InfinitePlaceMatrixSpace K n := (fun w => vL (g.1 w), fun w => vL (g.2 w))
def eI (p : InfinitePlaceMatrixSpace K n) : ArchimedeanGL₃ K n := (fun w => un (p.1 w), fun w => un (p.2 w))
theorem eI_vI_eq_self (g : ArchimedeanGL₃ K n) : eI (archimedeanMatrixOf g) = g := Prod.ext (funext fun w => un_of_symm_val _) (funext fun w => un_of_symm_val _)
theorem isOpenEmbedding_vI : IsOpenEmbedding (archimedeanMatrixOf : ArchimedeanGL₃ K n → InfinitePlaceMatrixSpace K n) := (pi_emb isOpenEmbedding_vL).prodMap (pi_emb isOpenEmbedding_vL)
def RR (p : InfinitePlaceMatrixSpace K n) : ℝ := (∏ w, (‖(of (p.1 w)).det‖ ^ n)⁻¹) * ∏ w, (‖(of (p.2 w)).det‖ ^ (2 * n))⁻¹
def inverseDetDensityGL (g : ArchimedeanGL₃ K n) : ℝ := RR (archimedeanMatrixOf g)
theorem RR_nonneg (p : InfinitePlaceMatrixSpace K n) : 0 ≤ RR p := by unfold RR; positivity
theorem measurable_RR : Measurable (RR : InfinitePlaceMatrixSpace K n → ℝ) := by
  have a : ∀ w, Measurable fun p : InfinitePlaceMatrixSpace K n => (‖(of (p.1 w)).det‖ ^ n)⁻¹ := fun w => by
    have : Continuous fun p : InfinitePlaceMatrixSpace K n => ‖(of (p.1 w)).det‖ ^ n :=
      ((det_cont (𝕜 := ℝ) (n := n)).comp ((continuous_apply w).comp continuous_fst)).norm.pow n
    exact this.measurable.inv
  have b : ∀ w, Measurable fun p : InfinitePlaceMatrixSpace K n => (‖(of (p.2 w)).det‖ ^ (2 * n))⁻¹ := fun w => by
    have : Continuous fun p : InfinitePlaceMatrixSpace K n => ‖(of (p.2 w)).det‖ ^ (2 * n) :=
      ((det_cont (𝕜 := ℂ) (n := n)).comp ((continuous_apply w).comp continuous_snd)).norm.pow _
    exact this.measurable.inv
  exact (Finset.measurable_fun_prod _ fun w _ => a w).mul (Finset.measurable_fun_prod _ fun w _ => b w)
theorem zero_lt_jI (g : ArchimedeanGL₃ K n) : 0 < inverseDetDensityGL g := by
  refine mul_pos (Finset.prod_pos fun w _ => ?_) (Finset.prod_pos fun w _ => ?_)
  · exact inv_pos.2 (pow_pos (norm_pos_iff.2 (det_generalLinear_entries_ne_zero _)) _)
  · exact inv_pos.2 (pow_pos (norm_pos_iff.2 (det_generalLinear_entries_ne_zero _)) _)
theorem continuous_archimedeanJacobian : Continuous (inverseDetDensityGL : ArchimedeanGL₃ K n → ℝ) := by
  refine Continuous.mul (continuous_finsetProd _ fun w _ => ?_) (continuous_finsetProd _ fun w _ => ?_)
  · exact ((nrm_cont.comp ((continuous_apply w).comp continuous_fst)).pow n).inv₀ fun g =>
      pow_ne_zero _ (norm_ne_zero_iff.2 (det_generalLinear_entries_ne_zero _))
  · exact ((nrm_cont.comp ((continuous_apply w).comp continuous_snd)).pow _).inv₀ fun g =>
      pow_ne_zero _ (norm_ne_zero_iff.2 (det_generalLinear_entries_ne_zero _))
theorem archimedeanJacobian_mul (a b : ArchimedeanGL₃ K n) : inverseDetDensityGL (a * b) = inverseDetDensityGL a * inverseDetDensityGL b := by
  simp only [inverseDetDensityGL, RR, archimedeanMatrixOf, vL, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul, Equiv.apply_symm_apply, det_mul,
    norm_mul, mul_pow, mul_inv, Finset.prod_mul_distrib]
  ring
theorem density_eq_zero_of_notMem_range_generalLinear (p : InfinitePlaceMatrixSpace K n) (hp : p ∉ range (archimedeanMatrixOf : ArchimedeanGL₃ K n → InfinitePlaceMatrixSpace K n)) : RR p = 0 := by
  by_cases h1 : ∃ w, (of (p.1 w)).det = 0
  · obtain ⟨w, hw⟩ := h1
    have n0 : n ≠ 0 := by
      rintro rfl; simp at hw
    rw [RR, Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw, n0]), zero_mul]
  by_cases h2 : ∃ w, (of (p.2 w)).det = 0
  · obtain ⟨w, hw⟩ := h2
    have n0 : n ≠ 0 := by
      rintro rfl; simp at hw
    rw [RR, Finset.prod_eq_zero (s := Finset.univ) (Finset.mem_univ w) (by simp [hw, n0]), mul_zero]
  push Not at h1 h2
  exact (hp ⟨eI p, Prod.ext (funext fun w => vL_un_of_det_ne_zero (h1 w)) (funext fun w => vL_un_of_det_ne_zero (h2 w))⟩).elim
def LA (A : ArchimedeanGL₃ K n) (p : InfinitePlaceMatrixSpace K n) : InfinitePlaceMatrixSpace K n := (fun w => sw (A.1 w).val 1 (p.1 w), fun w => sw (A.2 w).val 1 (p.2 w))
theorem LA_vI_eq_vI_mul (A g : ArchimedeanGL₃ K n) : LA A (archimedeanMatrixOf g) = archimedeanMatrixOf (A * g) := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;> simp [LA, archimedeanMatrixOf, vL, sw]
theorem archimedeanLeftMul_inv_cancel (A : ArchimedeanGL₃ K n) (p : InfinitePlaceMatrixSpace K n) : LA A⁻¹ (LA A p) = p := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;> simp [LA, sw, ← Matrix.mul_assoc]
theorem measurable_LA (A : ArchimedeanGL₃ K n) : Measurable (LA A) := by
  have a : Continuous (LA A) := by
    refine Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
    · exact (continuous_matrix_mul_left_entries _).comp ((continuous_apply w).comp continuous_fst)
    · exact (continuous_matrix_mul_left_entries _).comp ((continuous_apply w).comp continuous_snd)
  exact a.measurable
theorem measure_pi_ofReal_smul {ι X : Type} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Measure.pi (fun i => ENNReal.ofReal (c i) • μ) = ENNReal.ofReal (∏ i, c i) • Measure.pi fun _ : ι => μ := by
  have : ∀ i, SigmaFinite (ENNReal.ofReal (c i) • μ) := fun i => inferInstanceAs (SigmaFinite ((c i).toNNReal • μ))
  refine Measure.pi_eq (μ := fun i => ENNReal.ofReal (c i) • μ) fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ => hc i]
theorem hJ (A : ArchimedeanGL₃ K n) : (mW K n).map (LA A) = ENNReal.ofReal (inverseDetDensityGL A) • mW K n := by
  have s1 : ∀ w, SigmaFinite ((volume : Measure (Mt ℝ n)).map (sw (A.1 w).val 1)) := fun w => by
    rw [map_volume_real_matrix_mul_left]; exact inferInstanceAs (SigmaFinite ((‖(A.1 w).val.det‖ ^ n)⁻¹.toNNReal • volume))
  have s2 : ∀ w, SigmaFinite ((volume : Measure (Mt ℂ n)).map (sw (A.2 w).val 1)) := fun w => by
    rw [map_volume_complex_matrix_mul_left]; exact inferInstanceAs (SigmaFinite ((‖(A.2 w).val.det‖ ^ (2 * n))⁻¹.toNNReal • volume))
  have e1 := Measure.pi_map_pi (μ := fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) (f := fun w => sw (A.1 w).val 1)
    fun w => (continuous_matrix_mul_left_entries _).measurable.aemeasurable
  have e2 := Measure.pi_map_pi (μ := fun _ : AutomorphicRepresentationsGL.CP K => (volume : Measure (Mt ℂ n))) (f := fun w => sw (A.2 w).val 1)
    fun w => (continuous_matrix_mul_left_entries _).measurable.aemeasurable
  simp only [map_volume_real_matrix_mul_left, map_volume_complex_matrix_mul_left] at e1 e2
  rw [measure_pi_ofReal_smul _ _ fun w => by positivity] at e1 e2
  have m1 : Measurable fun (x : AutomorphicRepresentationsGL.RP K → Mt ℝ n) w => sw (A.1 w).val 1 (x w) :=
    CompatibilityTheory.measurable_pi_lambda _ fun w => (continuous_matrix_mul_left_entries _).measurable.comp (measurable_pi_apply w)
  have m2 : Measurable fun (x : AutomorphicRepresentationsGL.CP K → Mt ℂ n) w => sw (A.2 w).val 1 (x w) :=
    CompatibilityTheory.measurable_pi_lambda _ fun w => (continuous_matrix_mul_left_entries _).measurable.comp (measurable_pi_apply w)
  have je : inverseDetDensityGL A = (∏ w, (‖(A.1 w).val.det‖ ^ n)⁻¹) * ∏ w, (‖(A.2 w).val.det‖ ^ (2 * n))⁻¹ := rfl
  have e : LA A = Prod.map (fun (x : AutomorphicRepresentationsGL.RP K → Mt ℝ n) w => sw (A.1 w).val 1 (x w))
    (fun (x : AutomorphicRepresentationsGL.CP K → Mt ℂ n) w => sw (A.2 w).val 1 (x w)) := rfl
  rw [mW, e, ← Measure.map_prod_map _ _ m1 m2, e1, e2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ => by positivity), je]
theorem godementJacquet_density_eq_archimedean (p : ((AutomorphicRepresentationsGL.RP K → Mt ℝ n) × (AutomorphicRepresentationsGL.CP K → Mt ℂ n)) × GF K n) : E5.dX p = (RR p.1 : ℂ) := by
  simp only [E5.dX, RR]
  push_cast
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Complex.cpow_neg, Complex.cpow_natCast]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Complex.cpow_neg, show (2 * (n : ℂ)) = ((2 * n : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
instance : SFinite (mW K n) := by
  have a : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.RP K => (volume : Measure (Mt ℝ n))) := inferInstance
  have b : SigmaFinite (Measure.pi fun _ : AutomorphicRepresentationsGL.CP K => (volume : Measure (Mt ℂ n))) := inferInstance
  unfold mW; infer_instance
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem haarDec : E5.HaarDec := by
  intro K _ _ n _ _ μ μf h1 h2
  have sc : SecondCountableTopology (GF K n) := by first | exact SymplecticTransfer.glSecondCountable | infer_instance
  have sc' : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := by
    first | exact sc | exact SymplecticTransfer.glSecondCountable | infer_instance
  have sce : SecondCountableTopologyEither (ArchimedeanGL₃ K n) (GF K n) := ⟨Or.inr sc⟩
  have hX : (gMeas : MeasurableSpace (G K n)) = @Prod.instMeasurableSpace (ArchimedeanGL₃ K n) (GF K n) _ _ :=
    (Prod.borelSpace (α := ArchimedeanGL₃ K n) (β := GF K n)).measurable_eq.symm
  have hH : (PullbackDensityMeasure (mW K n) (archimedeanMatrixOf : ArchimedeanGL₃ K n → InfinitePlaceMatrixSpace K n) inverseDetDensityGL).IsHaarMeasure :=
    haar_of isOpenEmbedding_vI continuous_archimedeanJacobian zero_lt_jI archimedeanJacobian_mul measurable_LA LA_vI_eq_vI_mul archimedeanLeftMul_inv_cancel hJ
  obtain ⟨c, c0, h⟩ := core (mX := gMeas) hX (mW K n) measurable_RR RR_nonneg isOpenEmbedding_vI.measurableEmbedding eI_vI_eq_self
    (PullbackDensityMeasure (mW K n) (archimedeanMatrixOf : ArchimedeanGL₃ K n → InfinitePlaceMatrixSpace K n) inverseDetDensityGL) (map_Hm_eq_withDensity isOpenEmbedding_vI measurable_RR (fun _ => rfl) density_eq_zero_of_notMem_range_generalLinear continuous_archimedeanJacobian) μ μf
  refine ⟨c, c0, fun F => ?_⟩
  simp only [godementJacquet_density_eq_archimedean]
  exact h F
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
