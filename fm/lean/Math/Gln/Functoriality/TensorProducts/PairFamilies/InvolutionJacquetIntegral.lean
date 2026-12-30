import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeBound
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GindikinKarpelevich
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.P
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections SymplecticTransfer
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem uN_eq_uG (Y : NP n → 𝕜) : uN Y = ArchimedeanWhittakerTheory.Jac.uG Y := ArchimedeanWhittakerTheory.GaugeTorusIntegral.unipotentOfCoordinates_eq Y
theorem lintegral_unipotent_mul_right {u : G 𝕜 n} (hu : UniT u) {f : G 𝕜 n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Y : NP n → 𝕜, f (uN Y * u) = ∫⁻ Y : NP n → 𝕜, f (uN Y) := by
  simp only [uN_eq_uG, G4.unitriangular_mul_eq_rightMulCoord hu]
  exact (G4.tR_mp hu).lintegral_comp (f := fun Y => f (ArchimedeanWhittakerTheory.Jac.uG Y)) (hf.comp ArchimedeanWhittakerTheory.Jac.continuous_unitriangularOf.measurable)
theorem lt_lint {u : G 𝕜 n} (hu : UniT u) {f : G 𝕜 n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Y : NP n → 𝕜, f (u * uN Y) = ∫⁻ Y : NP n → 𝕜, f (uN Y) := ArchimedeanWhittakerTheory.GaugeTorusIntegral.lint_left hu hf
def CoordinateUnitBall : Set (G 𝕜 n) := {g | ∀ p : NP n, ‖g.val p.1.1 p.1.2‖ ≤ 1}
theorem measurableSet_coordinateUnitBall : MeasurableSet (CoordinateUnitBall (𝕜 := 𝕜) (n := n)) := by
  have : CoordinateUnitBall (𝕜 := 𝕜) (n := n) = ⋂ p : NP n, {g : G 𝕜 n | ‖g.val p.1.1 p.1.2‖ ≤ 1} := by ext g; simp [CoordinateUnitBall]
  rw [this]
  refine (isClosed_iInter fun p => isClosed_le ?_ continuous_const).measurableSet
  exact continuous_norm.comp (Units.continuous_val.matrix_elem p.1.1 p.1.2)
theorem uN_val_apply₂ (Y : NP n → 𝕜) (p : NP n) : (uN Y).val p.1.1 p.1.2 = Y p := by
  rw [uN_eq_uG, ArchimedeanWhittakerTheory.Jac.unitriangularOf_val, Matrix.add_apply, ArchimedeanWhittakerTheory.Jac.strictUpper_apply, Matrix.one_apply_ne p.2.ne, zero_add]
theorem preimage_coordinateUnitBall : (fun Y : NP n → 𝕜 => uN Y) ⁻¹' CoordinateUnitBall = Metric.closedBall 0 1 := by
  ext Y
  simp only [mem_preimage, CoordinateUnitBall, mem_setOf_eq, uN_val_apply₂, mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).symm
theorem lintegral_coordinateUnitBall_pos : 0 < ∫⁻ Z : NP n → 𝕜, (CoordinateUnitBall (𝕜 := 𝕜) (n := n)).indicator 1 (uN Z) ∧
    ∫⁻ Z : NP n → 𝕜, (CoordinateUnitBall (𝕜 := 𝕜) (n := n)).indicator 1 (uN Z) < ∞ := by
  have e : ∫⁻ Z : NP n → 𝕜, (CoordinateUnitBall (𝕜 := 𝕜) (n := n)).indicator 1 (uN Z) = volume (Metric.closedBall (0 : NP n → 𝕜) 1) := by
    rw [← preimage_coordinateUnitBall, ← lintegral_indicator_one (measurableSet_coordinateUnitBall.preimage (by exact ArchimedeanWhittakerTheory.GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.measurable))]
    rfl
  rw [e]
  exact ⟨Metric.measure_closedBall_pos _ _ one_pos, measure_closedBall_lt_top⟩
theorem lint_inv {f : G 𝕜 n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Y : NP n → 𝕜, f (uN Y)⁻¹ = ∫⁻ Y : NP n → 𝕜, f (uN Y) := by
  set H : G 𝕜 n → ℝ≥0∞ := (CoordinateUnitBall (𝕜 := 𝕜) (n := n)).indicator 1 with hH
  have Hm : Measurable H := (measurable_const.indicator measurableSet_coordinateUnitBall)
  obtain ⟨c0, c1⟩ := lintegral_coordinateUnitBall_pos (𝕜 := 𝕜) (n := n)
  have uc : Continuous (fun Y : NP n → 𝕜 => uN Y) := ArchimedeanWhittakerTheory.GaugeTorusIntegral.continuous_unipotentOfCoordinates₂
  have uni : ∀ Y : NP n → 𝕜, UniT (uN Y) := ArchimedeanWhittakerTheory.GaugeTorusIntegral.uniT_uN
  have m2 : ∀ (F : G 𝕜 n → G 𝕜 n → ℝ≥0∞), Measurable (Function.uncurry F) →
      Measurable (Function.uncurry fun Y Z : NP n → 𝕜 => F (uN Y) (uN Z)) := fun F hF =>
    hF.comp ((uc.comp continuous_fst).prodMk (uc.comp continuous_snd)).measurable
  have mc : ∀ φ : (NP n → 𝕜) × (NP n → 𝕜) → G 𝕜 n, Continuous φ → Measurable fun p => f (φ p) := fun φ hφ => hf.comp hφ.measurable
  have mh : ∀ φ : (NP n → 𝕜) × (NP n → 𝕜) → G 𝕜 n, Continuous φ → Measurable fun p => H (φ p) := fun φ hφ => Hm.comp hφ.measurable
  have key : (∫⁻ Y : NP n → 𝕜, f (uN Y)⁻¹) * ∫⁻ Z : NP n → 𝕜, H (uN Z) = (∫⁻ Y : NP n → 𝕜, f (uN Y)) * ∫⁻ Z : NP n → 𝕜, H (uN Z) := by
    calc (∫⁻ Y : NP n → 𝕜, f (uN Y)⁻¹) * ∫⁻ Z : NP n → 𝕜, H (uN Z)
        = ∫⁻ Y : NP n → 𝕜, ∫⁻ Z : NP n → 𝕜, f (uN Y)⁻¹ * H (uN Y * uN Z) := by
          rw [← lintegral_mul_const' _ _ c1.ne]
          refine lintegral_congr fun Y => ?_
          rw [lintegral_const_mul (f := fun Z => H (uN Y * uN Z)) _ (Hm.comp ((continuous_const.mul uc).measurable))]
          congr 1
          exact (lt_lint (uni Y) Hm).symm
      _ = ∫⁻ Z : NP n → 𝕜, ∫⁻ Y : NP n → 𝕜, f (uN Y)⁻¹ * H (uN Y * uN Z) :=
          lintegral_lintegral_swap (by
            refine Measurable.aemeasurable ?_
            exact (mc (fun p => (uN p.1)⁻¹) ((uc.comp continuous_fst).inv)).mul
              (mh (fun p => uN p.1 * uN p.2) ((uc.comp continuous_fst).mul (uc.comp continuous_snd))))
      _ = ∫⁻ Z : NP n → 𝕜, ∫⁻ Y : NP n → 𝕜, f (uN Z * (uN Y)⁻¹) * H (uN Y) := by
          refine lintegral_congr fun Z => ?_
          have := lintegral_unipotent_mul_right (uni Z).inv (f := fun g => f g⁻¹ * H (g * uN Z))
            ((hf.comp measurable_inv).mul (Hm.comp (continuous_id.mul continuous_const).measurable))
          rw [← this]
          refine lintegral_congr fun Y => ?_
          simp only [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
      _ = ∫⁻ Y : NP n → 𝕜, ∫⁻ Z : NP n → 𝕜, f (uN Z * (uN Y)⁻¹) * H (uN Y) :=
          lintegral_lintegral_swap (by
            refine Measurable.aemeasurable ?_
            exact (mc (fun p => uN p.1 * (uN p.2)⁻¹) ((uc.comp continuous_fst).mul (uc.comp continuous_snd).inv)).mul
              (mh (fun p => uN p.2) (uc.comp continuous_snd)))
      _ = ∫⁻ Y : NP n → 𝕜, (∫⁻ Z : NP n → 𝕜, f (uN Z)) * H (uN Y) := by
          refine lintegral_congr fun Y => ?_
          rw [lintegral_mul_const (f := fun Z => f (uN Z * (uN Y)⁻¹)) _ (hf.comp (uc.mul continuous_const).measurable)]
          congr 1
          exact lintegral_unipotent_mul_right (uni Y).inv hf
      _ = _ := lintegral_const_mul _ (Hm.comp uc.measurable)
  exact (ENNReal.mul_left_inj c0.ne' c1.ne).1 key
def iv (Y : NP n → 𝕜) : NP n → 𝕜 := ArchimedeanWhittakerTheory.Jac.cU (uN Y)⁻¹
theorem uN_iv_eq_inv (Y : NP n → 𝕜) : uN (iv Y) = (uN Y)⁻¹ := by
  rw [uN_eq_uG, iv, ArchimedeanWhittakerTheory.Jac.uG_cU_of_uniT (ArchimedeanWhittakerTheory.GaugeTorusIntegral.uniT_uN Y).inv]
theorem cU_uN_eq_self (Y : NP n → 𝕜) : ArchimedeanWhittakerTheory.Jac.cU (uN Y) = Y := by rw [uN_eq_uG, ArchimedeanWhittakerTheory.Jac.cU_uG_eq_self]
theorem unipotentInvolution_involutive (Y : NP n → 𝕜) : iv (iv Y) = Y := by rw [iv, uN_iv_eq_inv, inv_inv, cU_uN_eq_self]
theorem continuous_iv : Continuous (iv : (NP n → 𝕜) → NP n → 𝕜) :=
  ArchimedeanWhittakerTheory.Jac.continuous_aboveDiagonalEntries.comp (ArchimedeanWhittakerTheory.GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.inv)
def inversionMeasurableEquiv : (NP n → 𝕜) ≃ᵐ (NP n → 𝕜) where
  toFun := iv
  invFun := iv
  left_inv := unipotentInvolution_involutive
  right_inv := unipotentInvolution_involutive
  measurable_toFun := continuous_iv.measurable
  measurable_invFun := continuous_iv.measurable
theorem measurePreserving_inversionMeasurableEquiv : MeasurePreserving (inversionMeasurableEquiv (𝕜 := 𝕜) (n := n)) volume volume := by
  refine ⟨inversionMeasurableEquiv.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply inversionMeasurableEquiv.measurable hs, ← lintegral_indicator_one (inversionMeasurableEquiv.measurable hs), ← lintegral_indicator_one hs]
  have hF : Measurable fun g : G 𝕜 n => s.indicator (1 : (NP n → 𝕜) → ℝ≥0∞) (ArchimedeanWhittakerTheory.Jac.cU g) :=
    (measurable_const.indicator hs).comp ArchimedeanWhittakerTheory.Jac.continuous_aboveDiagonalEntries.measurable
  have := lint_inv hF
  simp only [cU_uN_eq_self] at this
  rw [← this]
  rfl
def coordinateSwapMeasurableEquiv : (NP n → 𝕜) ≃ᵐ (NP n → 𝕜) := (ArchimedeanWhittakerTheory.GaugeTorusIntegral.swE (𝕜 := 𝕜) (n := n)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
theorem measurePreserving_coordinateSwap : MeasurePreserving (coordinateSwapMeasurableEquiv (𝕜 := 𝕜) (n := n)) volume volume := by
  have h := @volume_measurePreserving_piCongrLeft _ _ _ _ (fun _ : NP n => 𝕜) (Function.Involutive.toPerm _ (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.indexSwap_involutive (n := n)))
    (fun _ => inferInstance) (fun _ => inferInstance)
  have e : ⇑(coordinateSwapMeasurableEquiv (𝕜 := 𝕜) (n := n)) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : NP n => 𝕜)
      (Function.Involutive.toPerm _ (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.indexSwap_involutive (n := n)))) := by
    funext Y p
    simp [coordinateSwapMeasurableEquiv, ArchimedeanWhittakerTheory.GaugeTorusIntegral.swE, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, LinearEquiv.funCongrLeft_apply]
  rw [e]; exact h
theorem antidiag_mul_transpose_mul_antidiag (u : G 𝕜 n) : Jn n 𝕜 * tr u * Jn n 𝕜 = starGL u := by
  refine Units.ext (Matrix.ext fun r c => ?_)
  rw [ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.J_conj, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.tr_val]
  simp [starGL]
theorem Jn_mul_tr_uN_mul_Jn (Y : NP n → 𝕜) : Jn n 𝕜 * tr (uN Y) * Jn n 𝕜 = (uN (ArchimedeanWhittakerTheory.GaugeTorusIntegral.swE Y))⁻¹ := by
  rw [← ArchimedeanWhittakerTheory.GaugeTorusIntegral.antidiagonal_conj_invTranspose_unipotent_inv, inv_inv]
theorem til_jacquetIntegral (b : Bool) (f : G 𝕜 n → ℂ) (g : G 𝕜 n) : contragredientWhittaker (LowerBorelJacquetIntegral b f) g = LowerBorelJacquetIntegral (!b) (contragredientWhittaker f) g := by
  set F : G 𝕜 n → ℂ := fun u => f (u * (Jn n 𝕜 * tr g)) * ps (!b) (supA u.val) with hF
  have e1 : LowerBorelJacquetIntegral (!b) (contragredientWhittaker f) g = ∫ Y : NP n → 𝕜, F (uN (ArchimedeanWhittakerTheory.GaugeTorusIntegral.swE Y))⁻¹ := by
    refine integral_congr_ae (.of_forall fun Y => ?_)
    have s : supA (uN (ArchimedeanWhittakerTheory.GaugeTorusIntegral.swE Y))⁻¹.val = -supA (uN Y).val := by
      rw [← Jn_mul_tr_uN_mul_Jn, antidiag_mul_transpose_mul_antidiag, superdiagonalSum_starGL (ArchimedeanWhittakerTheory.GaugeTorusIntegral.uniT_uN Y)]
    simp only [hF, contragredientWhittaker, Bool.not_not, s, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.ps_neg]
    rw [ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.J_tr_mul, Jn_mul_tr_uN_mul_Jn]
  have e2 : ∫ Y : NP n → 𝕜, F (uN (ArchimedeanWhittakerTheory.GaugeTorusIntegral.swE Y))⁻¹ = ∫ Y : NP n → 𝕜, F (uN Y)⁻¹ :=
    measurePreserving_coordinateSwap.integral_comp' (f := coordinateSwapMeasurableEquiv) (g := fun Y => F (uN Y)⁻¹)
  have e3 : ∫ Y : NP n → 𝕜, F (uN Y)⁻¹ = ∫ Y : NP n → 𝕜, F (uN Y) := by
    rw [← measurePreserving_inversionMeasurableEquiv.integral_comp' (f := inversionMeasurableEquiv) (g := fun Y => F (uN Y))]
    exact integral_congr_ae (.of_forall fun Y => by simp only [inversionMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, uN_iv_eq_inv])
  rw [e1, e2, e3]
  rfl
end FontaineMazurTheory.Z.P
