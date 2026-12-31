import Gln.Functoriality.TensorProducts.RelationToCuspForms.Convolution
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Calculus
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.PeterWeylAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FamilyDefs
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ContDiff Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.La
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (Cc)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
abbrev SquareMatrix₁₀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜
def ent (i j : Fin n) : SquareMatrix₁₀ 𝕜 n →ₗ[ℝ] 𝕜 where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def hilbertSchmidtDistSqToOne (M : SquareMatrix₁₀ 𝕜 n) : ℝ := ∑ i, ∑ j, ‖(M - 1) i j‖ ^ 2
theorem contDiff_qG : ContDiff ℝ ∞ (hilbertSchmidtDistSqToOne (𝕜 := 𝕜) (n := n)) := by
  unfold hilbertSchmidtDistSqToOne
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h : ContDiff ℝ ∞ fun M : SquareMatrix₁₀ 𝕜 n => ent i j M - (1 : SquareMatrix₁₀ 𝕜 n) i j :=
    (LinearMap.toContinuousLinearMap (ent (𝕜 := 𝕜) i j)).contDiff.sub contDiff_const
  exact (contDiff_norm_sq 𝕜).comp h
theorem hs_tr (A : SquareMatrix₁₀ 𝕜 n) : ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : 𝕜) = (Aᴴ * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast
  exact Finset.sum_comm
theorem qG_conj_of_mem_KK {u : G 𝕜 n} (hu : u ∈ MaximalCompactGL 𝕜 n) (X : SquareMatrix₁₀ 𝕜 n) : hilbertSchmidtDistSqToOne ((u⁻¹).val * X * u.val) = hilbertSchmidtDistSqToOne X := by
  have hu1 : u.valᴴ * u.val = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hu
  have hu' : u.val * u.valᴴ = 1 := mul_eq_one_comm.1 hu1
  have hi : (u⁻¹).val = u.valᴴ := by
    have : (u⁻¹).val = u.valᴴ * u.val * (u⁻¹).val := by rw [hu1, Matrix.one_mul]
    rw [this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e1 : (u⁻¹).val * X * u.val - 1 = u.valᴴ * (X - 1) * u.val := by
    rw [hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu1]
  unfold hilbertSchmidtDistSqToOne
  rw [e1]
  apply (RCLike.ofReal_injective (K := 𝕜))
  rw [hs_tr, hs_tr]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u.val u.valᴴ, hu', Matrix.one_mul, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hu', Matrix.mul_one]
theorem qG_nonneg (M : SquareMatrix₁₀ 𝕜 n) : 0 ≤ hilbertSchmidtDistSqToOne M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem ent_le (M : SquareMatrix₁₀ 𝕜 n) (i j) : ‖(M - 1) i j‖ ^ 2 ≤ hilbertSchmidtDistSqToOne M := by
  unfold hilbertSchmidtDistSqToOne
  have h1 := Finset.single_le_sum (f := fun j => ‖(M - 1) i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖(M - 1) i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith
theorem mat_le (M : SquareMatrix₁₀ 𝕜 n) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, ‖M i j‖ ≤ B) : ‖M‖ ≤ n * B := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ (⟨n * B, by positivity⟩ : NNReal) := Finset.sup_le fun i _ => by
    refine NNReal.coe_le_coe.1 ?_
    simp only [NNReal.coe_sum, coe_nnnorm]
    calc ∑ j, ‖M i j‖ ≤ ∑ j : Fin n, B := Finset.sum_le_sum fun j _ => h i j
      _ = n * B := by simp
  exact NNReal.coe_le_coe.2 this
theorem norm_sub_one_le_of_qG_lt {t : ℝ} (t0 : 0 < t) {M : SquareMatrix₁₀ 𝕜 n} (h : hilbertSchmidtDistSqToOne M < t ^ 2) : ‖M - 1‖ ≤ n * t :=
  mat_le _ t0.le fun i j => by
    have := ent_le M i j
    by_contra c; push Not at c; nlinarith [norm_nonneg ((M - 1) i j)]
theorem qG_one_eq_zero : hilbertSchmidtDistSqToOne (1 : SquareMatrix₁₀ 𝕜 n) = 0 := by simp [hilbertSchmidtDistSqToOne]
theorem exists_invariant_bump {U : Set (G 𝕜 n)} (hU : U ∈ 𝓝 (1 : G 𝕜 n)) :
    ∃ b : SquareMatrix₁₀ 𝕜 n → ℝ, ContDiff ℝ ∞ b ∧ (∀ M, 0 ≤ b M) ∧ (∀ k ∈ MaximalCompactGL 𝕜 n, ∀ M, b ((k⁻¹).val * M * k.val) = b M) ∧
      HasCompactSupport (fun g : G 𝕜 n => b g.val) ∧ ∫ g, b g.val ∂μG 𝕜 n = 1 ∧ ∀ g : G 𝕜 n, b g.val ≠ 0 → g ∈ U := by
  have hemb := Units.isOpenEmbedding_val (R := SquareMatrix₁₀ 𝕜 n)
  obtain ⟨K₀, k1, k2⟩ := exists_compact_mem_nhds (1 : G 𝕜 n)
  obtain ⟨V, hV, s⟩ := mem_comap.1 (hemb.isInducing.nhds_eq_comap 1 ▸ inter_mem hU k2)
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ρ / (2 * (n + 1)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have mt : (n : ℝ) * t < ρ := by
    rw [ht, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  let β : ContDiffBump (0 : ℝ) := ⟨t ^ 2 / 2, t ^ 2, by positivity, by nlinarith⟩
  have key : ∀ g : G 𝕜 n, β (hilbertSchmidtDistSqToOne g.val) ≠ 0 → g ∈ U ∩ K₀ := fun g hg => by
    have h1 : hilbertSchmidtDistSqToOne g.val ∈ Metric.ball (0 : ℝ) (t ^ 2) := by rw [← β.support_eq]; exact hg
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (qG_nonneg _)] at h1
    refine s (hρ ?_)
    rw [Metric.mem_ball, dist_eq_norm, Units.val_one]
    exact lt_of_le_of_lt (norm_sub_one_le_of_qG_lt t0 h1) mt
  have bc : Continuous fun g : G 𝕜 n => β (hilbertSchmidtDistSqToOne g.val) :=
    β.continuous.comp (contDiff_qG.continuous.comp Units.continuous_val)
  have bs : HasCompactSupport fun g : G 𝕜 n => β (hilbertSchmidtDistSqToOne g.val) := HasCompactSupport.intro k1 fun g hg => by
    by_contra e; exact hg (key g e).2
  have b1 : β (hilbertSchmidtDistSqToOne (1 : G 𝕜 n).val) = 1 := by
    rw [Units.val_one, qG_one_eq_zero]; exact β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  have p : 0 < ∫ g, β (hilbertSchmidtDistSqToOne g.val) ∂μG 𝕜 n := bc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) bs
    (fun _ => β.nonneg) (by rw [b1]; exact one_ne_zero)
  refine ⟨fun M => (∫ g, β (hilbertSchmidtDistSqToOne g.val) ∂μG 𝕜 n)⁻¹ * β (hilbertSchmidtDistSqToOne M), contDiff_const.mul (β.contDiff.comp contDiff_qG),
    fun M => mul_nonneg (inv_pos.2 p).le β.nonneg, fun k hk M => by simp only [qG_conj_of_mem_KK hk],
    bs.mul_left, by rw [integral_const_mul, inv_mul_cancel₀ p.ne'], fun g hg => (key g (right_ne_zero_of_mul hg)).1⟩
theorem exists_invariant_bump_complex {U : Set (G 𝕜 n)} (hU : U ∈ 𝓝 (1 : G 𝕜 n)) :
    ∃ b : SquareMatrix₁₀ 𝕜 n → ℝ, ContDiff ℝ ∞ (fun M => ((b M : ℝ) : ℂ)) ∧ Cc (fun g : G 𝕜 n => ((b g.val : ℝ) : ℂ)) ∧ (∀ M, 0 ≤ b M) ∧
      (∀ k ∈ MaximalCompactGL 𝕜 n, ∀ M, b ((k⁻¹).val * M * k.val) = b M) ∧ HasCompactSupport (fun g : G 𝕜 n => ((b g.val : ℝ) : ℂ)) ∧
      ∫ g, b g.val ∂μG 𝕜 n = 1 ∧ ∀ g : G 𝕜 n, b g.val ≠ 0 → g ∈ U := by
  obtain ⟨b, bd, b0, bi, bs, b1, bU⟩ := exists_invariant_bump hU
  have bs' : HasCompactSupport fun g : G 𝕜 n => ((b g.val : ℝ) : ℂ) := bs.comp_left (g := Complex.ofReal) rfl
  exact ⟨b, Complex.ofRealCLM.contDiff.comp bd, ⟨Complex.continuous_ofReal.comp (bd.continuous.comp Units.continuous_val), bs'⟩,
    b0, bi, bs', b1, bU⟩
theorem bump_near {b : SquareMatrix₁₀ 𝕜 n → ℝ} (bd : Continuous b) (b0 : ∀ M, 0 ≤ b M) (bs : HasCompactSupport fun g : G 𝕜 n => b g.val)
    (b1 : ∫ g, b g.val ∂μG 𝕜 n = 1) {W : Fn 𝕜 n} (hW : Continuous W) {δ : ℝ}
    (bU : ∀ g : G 𝕜 n, b g.val ≠ 0 → ‖W g - W 1‖ ≤ δ) : ‖RightConvolution₅ (fun g => ((b g.val : ℝ) : ℂ)) W 1 - W 1‖ ≤ δ := by
  have bc : Continuous fun g : G 𝕜 n => b g.val := bd.comp Units.continuous_val
  have ac : Continuous fun g : G 𝕜 n => ((b g.val : ℝ) : ℂ) := Complex.continuous_ofReal.comp bc
  have asupp : HasCompactSupport fun g : G 𝕜 n => ((b g.val : ℝ) : ℂ) := bs.comp_left (g := Complex.ofReal) rfl
  have aint : ∫ g, ((b g.val : ℝ) : ℂ) ∂μG 𝕜 n = 1 := by rw [integral_complex_ofReal, b1]; simp
  have I1 : Integrable (fun x => ((b x.val : ℝ) : ℂ) * W x) (μG 𝕜 n) :=
    (ac.mul hW).integrable_of_hasCompactSupport asupp.mul_right
  have I2 : Integrable (fun x => ((b x.val : ℝ) : ℂ) * W 1) (μG 𝕜 n) :=
    (ac.mul continuous_const).integrable_of_hasCompactSupport asupp.mul_right
  have e1 : RightConvolution₅ (fun g => ((b g.val : ℝ) : ℂ)) W 1 - W 1 = ∫ x, ((b x.val : ℝ) : ℂ) * (W x - W 1) ∂μG 𝕜 n := by
    simp only [RightConvolution₅, one_mul, mul_sub]
    rw [integral_sub I1 I2, integral_mul_const, aint, one_mul]
  rw [e1]
  have ib : Integrable (fun x => b x.val * δ) (μG 𝕜 n) :=
    (bc.mul continuous_const).integrable_of_hasCompactSupport bs.mul_right
  refine (norm_integral_le_of_norm_le ib (.of_forall fun x => ?_)).trans_eq ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b0 _)]
    by_cases e : b x.val = 0
    · rw [e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (bU x e) (b0 _)
  · rw [integral_mul_const, b1, one_mul]
theorem inv_shift (g₀ : G 𝕜 n) (M : SquareMatrix₁₀ 𝕜 n) (y : G 𝕜 n) :
    Ring.inverse M * (g₀ * y).val = Ring.inverse ((g₀⁻¹).val * M) * y.val := by
  by_cases hM : IsUnit M
  · obtain ⟨m, rfl⟩ := hM
    have e : (g₀⁻¹).val * m.val = ((g₀⁻¹ : G 𝕜 n) * m : (SquareMatrix₁₀ 𝕜 n)ˣ).val := (Units.val_mul _ _).symm
    rw [e, Ring.inverse_unit, Ring.inverse_unit, _root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, mul_assoc]
  · have h2 : ¬ IsUnit ((g₀⁻¹).val * M) := fun h => hM (by
      have := (g₀.isUnit).mul h
      rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at this)
    rw [Ring.inverse_non_unit _ hM, Ring.inverse_non_unit _ h2, zero_mul, zero_mul]
set_option synthInstance.maxHeartbeats 400000 in
theorem rc_smooth {a : SquareMatrix₁₀ 𝕜 n → ℂ} (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport fun g : G 𝕜 n => a g.val)
    {W : Fn 𝕜 n} (hW : Continuous W) : SmoothG (RightConvolution₅ (fun x => a x.val) W) := by
  set F' : SquareMatrix₁₀ 𝕜 n → ℂ := fun M => ∫ y, a (Ring.inverse M * y.val) * W y ∂μG 𝕜 n with hF'
  have key : ∀ g : G 𝕜 n, RightConvolution₅ (fun x => a x.val) W g = F' g.val := fun g => by
    simp only [RightConvolution₅, hF', Ring.inverse_unit]
    rw [← integral_mul_left_eq_self (fun y => a ((g⁻¹).val * y.val) * W y) g]
    simp only [← Units.val_mul, inv_mul_cancel_left]
  have hemb := Units.isOpenEmbedding_val (R := SquareMatrix₁₀ 𝕜 n)
  have : OpensMeasurableSpace (G 𝕜 n) := BorelSpace.opensMeasurable
  have cda : ∀ g₀ : G 𝕜 n, ContDiffAt ℝ ∞ F' g₀.val := fun g₀ => by
    obtain ⟨Wc, hWc, W1⟩ := exists_compact_mem_nhds (1 : G 𝕜 n)
    have hr : Continuous fun y : G 𝕜 n => (y.val : SquareMatrix₁₀ 𝕜 n) := Units.continuous_val
    have h0 := (RankinSelbergTheory.S1.iteratedFDeriv_convolution_eq_integral (ν := μG 𝕜 n) (A := SquareMatrix₁₀ 𝕜 n) ha (r := fun y : G 𝕜 n => y.val) hr
      (f := fun y => W (g₀ * y)) (hW.comp (continuous_const.mul continuous_id)) (s0 := Units.val '' interior Wc)
      (S := Units.val '' Wc) (hemb.isOpenMap _ isOpen_interior) ⟨1, mem_interior_iff_mem_nhds.2 W1, rfl⟩
      (hWc.image Units.continuous_val) (image_mono interior_subset) (by rintro _ ⟨h, -, rfl⟩; exact h.isUnit)
      (Kc := Wc * tsupport fun g : G 𝕜 n => a g.val) (hWc.mul hs) (by
        rintro y hy _ ⟨h, hh, rfl⟩
        rw [Ring.inverse_unit, ← Units.val_mul]
        by_contra c
        exact hy ⟨h, interior_subset hh, h⁻¹ * y, subset_tsupport _ c, by simp⟩)).1
    have e : F' = (fun M => ∫ y, a (Ring.inverse M * y.val) * W (g₀ * y) ∂μG 𝕜 n) ∘ (fun M => (g₀⁻¹).val * M) := funext fun M => by
      simp only [hF', Function.comp]
      rw [← integral_mul_left_eq_self (fun y => a (Ring.inverse M * y.val) * W y) g₀]
      simp only [inv_shift]
    have e1 : (g₀⁻¹).val * g₀.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [e]
    refine ContDiffAt.comp _ (by rw [e1]; exact h0) (contDiff_const.mul contDiff_id).contDiffAt
  have hL := (LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv (m := Fin n) (n := Fin n) (α := 𝕜) ℝ).toLinearMap).contDiff
    (n := ∞)
  refine ⟨fun x => F' (Matrix.of x), fun x hx => ?_, fun g => key g⟩
  exact ((cda (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx)).comp x hL.contDiffAt).contDiffWithinAt
theorem rightConvolution_mul_of_conj_invariant {κ W : Fn 𝕜 n} {k : G 𝕜 n} (hκ : ∀ x, κ (k⁻¹ * x * k) = κ x) (g : G 𝕜 n) :
    RightConvolution₅ κ W (g * k) = RightConvolution₅ κ (fun y => W (y * k)) g := by
  have := (CyclicBaseChange.I.hI 𝕜 n).2.2.2.1
  show ∫ x, κ x * W (g * k * x) ∂μG 𝕜 n = ∫ x, κ x * W (g * x * k) ∂μG 𝕜 n
  have e1 := integral_mul_left_eq_self (μ := μG 𝕜 n) (fun x => κ x * W (g * k * x)) k⁻¹
  have e2 := integral_mul_right_eq_self (μ := μG 𝕜 n) (fun x => κ (k⁻¹ * x) * W (g * k * (k⁻¹ * x))) k
  rw [← e1, ← e2]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show κ (k⁻¹ * (x * k)) * W (g * k * (k⁻¹ * (x * k))) = κ x * W (g * x * k)
  rw [← mul_assoc k⁻¹, hκ]
  simp only [mul_assoc, mul_inv_cancel_left]
theorem rc_eqv {χ : Fin n → 𝕜 → ℂ} {κ W : Fn 𝕜 n} (h : Eqv χ W) : Eqv χ (RightConvolution₅ κ W) := fun b g hb => by
  simp only [RightConvolution₅, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show κ x * W (b * g * x) = _
  rw [mul_assoc, h _ _ hb]; ring
abbrev hK (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Measure (MaximalCompactGL 𝕜 n) := SymplecticTransfer.normalizedHaar (MaximalCompactGL 𝕜 n) univ
theorem haarCompact_isHaar_and_univ_eq_one : (hK 𝕜 n).IsHaarMeasure ∧ hK 𝕜 n univ = 1 := UnitaryConverseTheorem.SectionFamilyProducts.haarN_univ_isHaarMeasure_and_mass_one (MaximalCompactGL 𝕜 n) Loc.isCompact_unitaryMaximalCompact
instance isHaarMeasure_normalisedHaar : (hK 𝕜 n).IsHaarMeasure := haarCompact_isHaar_and_univ_eq_one.1
instance instFiniteAuxiliary : IsFiniteMeasure (hK 𝕜 n) := ⟨by rw [haarCompact_isHaar_and_univ_eq_one.2]; exact ENNReal.one_lt_top⟩
def avg (p : MaximalCompactGL 𝕜 n → ℂ) (W : Fn 𝕜 n) (g : G 𝕜 n) : ℂ := ∫ k, p k * W (g * k) ∂hK 𝕜 n
theorem avg_cont {p : MaximalCompactGL 𝕜 n → ℂ} (hp : Continuous p) {W : Fn 𝕜 n} (hW : Continuous W) : Continuous (avg p W) :=
  SymplecticTransfer.E5.cont_int (f := fun q : G 𝕜 n × MaximalCompactGL 𝕜 n => p q.2 * W (q.1 * q.2))
    ((hp.comp continuous_snd).mul (hW.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))
theorem avg_eqv {χ : Fin n → 𝕜 → ℂ} (p : MaximalCompactGL 𝕜 n → ℂ) {W : Fn 𝕜 n} (h : Eqv χ W) : Eqv χ (avg p W) := fun b g hb => by
  simp only [avg, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show p x * W (b * g * x) = _
  rw [mul_assoc, h _ _ hb]; ring
def kernelAverage (p : MaximalCompactGL 𝕜 n → ℂ) (b : Fn 𝕜 n) (y : G 𝕜 n) : ℂ := ∫ k, p k * b ((k : G 𝕜 n)⁻¹ * y) ∂hK 𝕜 n
theorem compactlySupported_kernelAverage {p : MaximalCompactGL 𝕜 n → ℂ} (hp : Continuous p) {b : Fn 𝕜 n} (hb : Cc b) : Cc (kernelAverage p b) := by
  have hK : IsCompact (Subtype.val '' (univ : Set (MaximalCompactGL 𝕜 n))) := isCompact_univ.image continuous_subtype_val
  refine ⟨SymplecticTransfer.E5.cont_int (f := fun q : G 𝕜 n × MaximalCompactGL 𝕜 n => p q.2 * b ((q.2 : G 𝕜 n)⁻¹ * q.1))
    ((hp.comp continuous_snd).mul (hb.1.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))),
    HasCompactSupport.intro (hK.mul hb.2) fun y hy => integral_eq_zero_of_ae (.of_forall fun k => ?_)⟩
  have : (k : G 𝕜 n)⁻¹ * y ∉ tsupport b := fun h => hy ⟨k, ⟨k, mem_univ _, rfl⟩, _, h, by simp⟩
  simp [image_eq_zero_of_notMem_tsupport this]
theorem rightConvolution_kernelAverage {p : MaximalCompactGL 𝕜 n → ℂ} (hp : Continuous p) {b : Fn 𝕜 n} (hb : Cc b) {W : Fn 𝕜 n} (hW : Continuous W) (g : G 𝕜 n) :
    RightConvolution₅ (kernelAverage p b) W g = avg p (RightConvolution₅ b W) g := by
  have hKc : IsCompact (Subtype.val '' (univ : Set (MaximalCompactGL 𝕜 n))) := isCompact_univ.image continuous_subtype_val
  have F : Integrable (Function.uncurry fun (y : G 𝕜 n) (k : MaximalCompactGL 𝕜 n) => p k * b ((k : G 𝕜 n)⁻¹ * y) * W (g * y))
      ((μG 𝕜 n).prod (hK 𝕜 n)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro ((hKc.mul hb.2).prod isCompact_univ)
      fun q hq => ?_)
    · exact ((hp.comp continuous_snd).mul (hb.1.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))).mul
        (hW.comp (continuous_const.mul continuous_fst))
    · simp only [Function.uncurry]
      have : (q.2 : G 𝕜 n)⁻¹ * q.1 ∉ tsupport b := fun h => hq ⟨⟨q.2, ⟨q.2, mem_univ _, rfl⟩, _, h, by simp⟩, mem_univ _⟩
      simp [image_eq_zero_of_notMem_tsupport this]
  show ∫ y, (∫ k, p k * b ((k : G 𝕜 n)⁻¹ * y) ∂hK 𝕜 n) * W (g * y) ∂μG 𝕜 n = ∫ k, p k * RightConvolution₅ b W (g * k) ∂hK 𝕜 n
  simp only [← integral_mul_const]
  rw [integral_integral_swap F]
  refine integral_congr_ae (.of_forall fun k => ?_)
  show ∫ y, p k * b ((k : G 𝕜 n)⁻¹ * y) * W (g * y) ∂μG 𝕜 n = p k * ∫ x, b x * W (g * k * x) ∂μG 𝕜 n
  rw [← integral_const_mul, ← integral_mul_left_eq_self (fun y => p k * b ((k : G 𝕜 n)⁻¹ * y) * W (g * y)) (k : G 𝕜 n)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inv_mul_cancel_left, mul_assoc]
end FontaineMazurTheory.Z.La
