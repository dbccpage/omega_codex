import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellPartition
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegrals
variable {x : LF}

local instance bKD : BorelSpace x.K := ⟨rfl⟩
local instance bH : BorelSpace (RamanujanSelberg.KO x.v 1) := ⟨rfl⟩
local instance cH : CompactSpace (RamanujanSelberg.KO x.v 1) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ 1)

def UnitNormCircle (x : LF) : Set x.K := {y | ‖y‖ = 1}

theorem Us_eq_sphere : UnitNormCircle x = Metric.sphere 0 1 := by ext y; simp [UnitNormCircle]

theorem isOpen_Us : IsOpen (UnitNormCircle x) := by
  rw [Us_eq_sphere]; exact IsUltrametricDist.isOpen_sphere (0 : x.K) one_ne_zero

theorem measurableSet_Us : MeasurableSet (UnitNormCircle x) := isOpen_Us.measurableSet

theorem map_mul_left_dx_eq_smul (D : Ms x) {c : x.K} (hc : c ≠ 0) :
    D.dx.map (fun y => c * y) = ‖c‖ₑ⁻¹ • D.dx := by
  have := D.haar
  let e : x.K ≃+ x.K := DistribMulAction.toAddEquiv x.K (Units.mk0 c hc)
  have he : Continuous e := continuous_const_smul (Units.mk0 c hc)
  have := e.isAddHaarMeasure_map D.dx he (continuous_const_smul (Units.mk0 c hc)⁻¹)
  have ee : (e : x.K → x.K) = fun y => c * y := rfl
  rw [← ee]
  have hs := Measure.isAddLeftInvariant_eq_smul (D.dx.map e) D.dx
  set B : Set x.K := {a | ‖a‖ ≤ 1}
  have hB : MeasurableSet B := ArtinGaloisProofs.SplitUnramifiedVector.measurableSet_norm_le 1
  have hB0 : D.dx B ≠ 0 := by
    have : IsOpen B := by
      have : B = Metric.closedBall 0 1 := by ext a; simp [B]
      rw [this]; exact IsUltrametricDist.isOpen_closedBall (0 : x.K) one_ne_zero
    exact this.measure_ne_zero D.dx ⟨0, by simp [B]⟩
  have hBt : D.dx B ≠ ⊤ := by
    have : B = Metric.closedBall 0 1 := by ext a; simp [B]
    rw [this]; exact (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow hc
  have h1 := congrArg (fun ν : Measure x.K => ν B) hs
  rw [Measure.map_apply he.measurable hB, Measure.smul_apply] at h1
  have pre : e ⁻¹' B = {a | ‖a‖ ≤ SymplecticTransfer.qv x.v ^ (-k)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, ee, norm_mul, hk]
    rw [_root_.zpow_neg, ← one_div, le_div_iff₀ (zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) k), mul_comm]
  rw [pre, ArtinGaloisProofs.SplitUnramifiedVector.hball D.dx (-k)] at h1
  have h2 : ENNReal.ofReal (SymplecticTransfer.qv x.v ^ (-k)) = ‖c‖ₑ⁻¹ := by
    rw [← ofReal_norm, hk, ← ENNReal.ofReal_inv_of_pos (zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) k), _root_.zpow_neg]
  rw [h2, ENNReal.smul_def, smul_eq_mul] at h1
  have hr := ((ENNReal.mul_left_inj hB0 hBt).1 h1).symm
  rw [hs]
  ext s _
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, hr]


def RankOneUnitEntry (k : RamanujanSelberg.KO x.v 1) : x.K := k.1.val 0 0

theorem continuous_unit_entry : Continuous (RankOneUnitEntry (x := x)) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0

theorem unit_entry_mul (g h : RamanujanSelberg.KO x.v 1) : RankOneUnitEntry (g * h) = RankOneUnitEntry g * RankOneUnitEntry h := by
  show (g.1 * h.1).val 0 0 = _
  rw [Units.val_mul, mul_apply, Fin.sum_univ_one]
  rfl

theorem Ek_map_one : RankOneUnitEntry (1 : RamanujanSelberg.KO x.v 1) = 1 := by
  show ((1 : x.G 1) : Matrix (Fin 1) (Fin 1) x.K) 0 0 = 1
  simp

theorem Ek_injective : Function.Injective (RankOneUnitEntry (x := x)) := fun g h e =>
  Subtype.ext (Units.ext (Matrix.ext fun i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact e))

theorem norm_Ek_eq_one (k : RamanujanSelberg.KO x.v 1) : ‖RankOneUnitEntry k‖ = 1 := by
  have := ArtinGaloisProofs.GodementJacquetCases.mem_integralGL_one_iff.1 k.2
  rwa [det_fin_one] at this

theorem range_Ek : Set.range (RankOneUnitEntry (x := x)) = UnitNormCircle x := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩; exact norm_Ek_eq_one k
  · intro hy
    have hy' : ‖y‖ = 1 := hy
    have h0 : (Matrix.of fun _ _ : Fin 1 => y).det ≠ 0 := by
      rw [det_fin_one, of_apply]; intro h; rw [h, norm_zero] at hy'; exact zero_ne_one hy'
    let g : x.G 1 := GeneralLinearGroup.mkOfDetNeZero _ h0
    have hg : g ∈ RamanujanSelberg.KO x.v 1 := ArtinGaloisProofs.GodementJacquetCases.mem_integralGL_one_iff.2 (by
      show ‖(Matrix.of fun _ _ : Fin 1 => y).det‖ = 1
      rw [det_fin_one, of_apply]; exact hy')
    exact ⟨⟨g, hg⟩, rfl⟩

theorem isOpenEmbedding_Ek : IsOpenEmbedding (RankOneUnitEntry (x := x)) :=
  ⟨(continuous_unit_entry.isClosedEmbedding Ek_injective).isEmbedding, by rw [range_Ek]; exact isOpen_Us⟩

theorem measurableEmbedding_Ek : MeasurableEmbedding (RankOneUnitEntry (x := x)) := isOpenEmbedding_Ek.measurableEmbedding

theorem image_Ek_preimage_mul_left (g : RamanujanSelberg.KO x.v 1) (s : Set (RamanujanSelberg.KO x.v 1)) :
    RankOneUnitEntry '' ((fun h => g * h) ⁻¹' s) = (fun y => RankOneUnitEntry g * y) ⁻¹' (RankOneUnitEntry '' s) := by
  ext y
  constructor
  · rintro ⟨h, hs, rfl⟩
    exact ⟨g * h, hs, unit_entry_mul g h⟩
  · rintro ⟨h', hs, e⟩
    refine ⟨g⁻¹ * h', ?_, ?_⟩
    · show g * (g⁻¹ * h') ∈ s
      rwa [mul_inv_cancel_left]
    · rw [unit_entry_mul, e, ← mul_assoc, ← unit_entry_mul, inv_mul_cancel, Ek_map_one, one_mul]

theorem nu_haar (D : Ms x) : (D.dx.comap (RankOneUnitEntry (x := x))).IsHaarMeasure := by
  have := D.haar
  have me := measurableEmbedding_Ek (x := x)
  have i1 : IsFiniteMeasureOnCompacts (D.dx.comap (RankOneUnitEntry (x := x))) := ⟨fun K hK => by
    rw [me.comap_apply]; exact (hK.image continuous_unit_entry).measure_lt_top⟩
  have i3 : Measure.IsOpenPosMeasure (D.dx.comap (RankOneUnitEntry (x := x))) := ⟨fun U hU hne => by
    rw [me.comap_apply]
    exact (isOpenEmbedding_Ek.isOpenMap U hU).measure_ne_zero D.dx (hne.image RankOneUnitEntry)⟩
  have i2 : Measure.IsMulLeftInvariant (D.dx.comap (RankOneUnitEntry (x := x))) := ⟨fun g => by
    ext s hs
    rw [Measure.map_apply (continuous_const_mul g).measurable hs, me.comap_apply, me.comap_apply, image_Ek_preimage_mul_left,
      ← Measure.map_apply (continuous_const_mul (RankOneUnitEntry g)).measurable (me.measurableSet_image' hs)]
    have h0 : RankOneUnitEntry g ≠ 0 := by intro h; have := norm_Ek_eq_one g; rw [h, norm_zero] at this; exact zero_ne_one this
    rw [map_mul_left_dx_eq_smul D h0]
    have : ‖RankOneUnitEntry g‖ₑ = 1 := by rw [← ofReal_norm, norm_Ek_eq_one, ENNReal.ofReal_one]
    rw [this, inv_one, one_smul]⟩
  exact Measure.IsHaarMeasure.mk

theorem measure_unitNormCircle_ne_zero_ne_top (D : Ms x) : D.dx (UnitNormCircle x) ≠ 0 ∧ D.dx (UnitNormCircle x) ≠ ⊤ := by
  have := D.haar
  refine ⟨isOpen_Us.measure_ne_zero D.dx ⟨1, by simp [UnitNormCircle]⟩, ?_⟩
  rw [← range_Ek, ← Set.image_univ]
  exact (isCompact_univ.image continuous_unit_entry).measure_lt_top.ne

theorem map_haar_unit_entry (D : Ms x) : (D.dk 1).map RankOneUnitEntry = ENNReal.ofReal ((D.dk 1 Set.univ).toReal / vU D) • D.dx.restrict (UnitNormCircle x) := by
  have := nu_haar D
  have := D.haarK 1
  obtain ⟨c, -, hc⟩ := SymplecticTransfer.haar_eq_smul (D.dk 1) (D.dx.comap (RankOneUnitEntry (x := x)))
  have me := measurableEmbedding_Ek (x := x)
  have hU : D.dx.comap RankOneUnitEntry Set.univ = D.dx (UnitNormCircle x) := by rw [me.comap_apply, Set.image_univ, range_Ek]
  have hv : vU D = (D.dx (UnitNormCircle x)).toReal := rfl
  have hcr : (D.dk 1 Set.univ).toReal / vU D = c := by
    rw [hc, Measure.smul_apply, hU, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, hv, ENNReal.coe_toReal,
      mul_div_assoc, div_self (ENNReal.toReal_ne_zero.2 (measure_unitNormCircle_ne_zero_ne_top D)), mul_one]
  rw [hcr, ENNReal.ofReal_coe_nnreal, hc, Measure.map_smul, me.map_comap, range_Ek]
  rfl
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)

theorem lintegral_unit_entry (D : Ms x) (h : x.K → ℝ≥0∞) : ∫⁻ k, h (RankOneUnitEntry k) ∂D.dk 1 =
    ENNReal.ofReal ((D.dk 1 Set.univ).toReal / vU D) * ∫⁻ y in UnitNormCircle x, h y ∂D.dx := by
  rw [← measurableEmbedding_Ek.lintegral_map, map_haar_unit_entry, lintegral_smul_measure, smul_eq_mul]

theorem integral_unit_entry (D : Ms x) (h : x.K → ℂ) : ∫ k, h (RankOneUnitEntry k) ∂D.dk 1 =
    (((D.dk 1 Set.univ).toReal / vU D : ℝ) : ℂ) * ∫ y in UnitNormCircle x, h y ∂D.dx := by
  rw [← measurableEmbedding_Ek.integral_map, map_haar_unit_entry, integral_smul_measure, ENNReal.toReal_ofReal, Complex.real_smul]
  have := D.haarK 1
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end ArtinGaloisProofs.ShellIntegrals
