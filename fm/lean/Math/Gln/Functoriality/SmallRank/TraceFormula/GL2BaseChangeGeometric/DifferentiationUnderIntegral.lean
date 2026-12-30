import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SectionFormula
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.MatrixLebesgueMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SchwartzBruhatFinitePlaces
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.IntegrableWeight
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.OrbitalIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.MeasureTheory
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Oscillation
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ArchimedeanTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ProductFunctions
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.LatticeSumBounds
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.OrbitInvolution
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.GeneralisedLifts
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.CuspidalAlongTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.BesselInequality
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
section
open MeasureTheory Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
variable {T : Type} [MeasurableSpace T] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem stronglyMeasurable_fderiv_param {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : T → E → V) (hd : ∀ t, Differentiable ℝ (g t))
    (hm : ∀ a, StronglyMeasurable fun t => g t a) (a : E) : StronglyMeasurable fun t => fderiv ℝ (g t) a := by
  classical
  let b := Module.finBasis ℝ E
  let φ := fun k => LinearMap.toContinuousLinearMap (b.coord k)
  have dir : ∀ v : E, StronglyMeasurable fun t => fderiv ℝ (g t) a v := fun v => by
    refine stronglyMeasurable_of_tendsto (u := atTop)
      (f := fun (n : ℕ) t => (1 / ((n : ℝ) + 1))⁻¹ • (g t (a + (1 / ((n : ℝ) + 1)) • v) - g t a))
      (fun n => ((hm _).sub (hm _)).const_smul _) (tendsto_pi_nhds.2 fun t => ?_)
    have h : HasDerivAt (fun r : ℝ => g t (a + r • v)) (fderiv ℝ (g t) a v) 0 := (hd t a).hasFDerivAt.hasLineDerivAt v
    have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h
    have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
        have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
    have h4 := h2.comp h3
    simpa [Function.comp_def] using h4
  have e : (fun t => fderiv ℝ (g t) a) = fun t => ∑ k, (φ k).smulRight (fderiv ℝ (g t) a (b k)) := funext fun t => by
    ext x
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    conv_lhs => rw [← b.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ =>
    (ContinuousLinearMap.smulRightL ℝ E V (φ k)).continuous.comp_stronglyMeasurable (dir _)
theorem contDiff_integral_and_iteratedFDeriv {ρ : Measure T} (f : T → E → ℂ) (h1 : ∀ t, ContDiff ℝ ∞ (f t)) (h2 : ∀ a, Measurable fun t => f t a)
    (c : ℕ → T → ℝ) (hc : ∀ i, Integrable (c i) ρ) (h4 : ∀ i, ∀ᵐ t ∂ρ, ∀ a, ‖iteratedFDeriv ℝ i (f t) a‖ ≤ c i t) :
    ContDiff ℝ ∞ (fun a => ∫ t, f t a ∂ρ) ∧
      ∀ i a, iteratedFDeriv ℝ i (fun a => ∫ t, f t a ∂ρ) a = ∫ t, iteratedFDeriv ℝ i (f t) a ∂ρ := by
  have dI : ∀ i t, Differentiable ℝ (iteratedFDeriv ℝ i (f t)) := fun i t =>
    (h1 t).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  have sm : ∀ i a, StronglyMeasurable fun t => iteratedFDeriv ℝ i (f t) a := fun i => by
    induction i with
    | zero =>
      intro a
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp]
      exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.continuous.comp_stronglyMeasurable (h2 a).stronglyMeasurable
    | succ i ih =>
      intro a
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℂ).symm.continuous.comp_stronglyMeasurable
        (stronglyMeasurable_fderiv_param _ (dI i) ih a)
  have int : ∀ i a, Integrable (fun t => iteratedFDeriv ℝ i (f t) a) ρ := fun i a =>
    (hc i).mono' (sm i a).aestronglyMeasurable ((h4 i).mono fun t ht => ht a)
  have hd : ∀ i a, HasFDerivAt (fun a => ∫ t, iteratedFDeriv ℝ i (f t) a ∂ρ)
      (∫ t, fderiv ℝ (iteratedFDeriv ℝ i (f t)) a ∂ρ) a := fun i a =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := c (i + 1))
      (F := fun a t => iteratedFDeriv ℝ i (f t) a) (F' := fun a t => fderiv ℝ (iteratedFDeriv ℝ i (f t)) a) univ_mem
      (Eventually.of_forall fun x => (sm i x).aestronglyMeasurable) (int i a)
      (stronglyMeasurable_fderiv_param _ (dI i) (sm i) a).aestronglyMeasurable
      ((h4 (i + 1)).mono fun t ht x _ => by rw [norm_fderiv_iteratedFDeriv]; exact ht x) (hc _)
      (Eventually.of_forall fun t x _ => (dI i t x).hasFDerivAt)
  have key : ∀ i a, iteratedFDeriv ℝ i (fun a => ∫ t, f t a ∂ρ) a = ∫ t, iteratedFDeriv ℝ i (f t) a ∂ρ := fun i => by
    induction i with
    | zero =>
      intro a
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp]
      exact ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
    | succ i ih =>
      intro a
      have : iteratedFDeriv ℝ i (fun a => ∫ t, f t a ∂ρ) = fun a => ∫ t, iteratedFDeriv ℝ i (f t) a ∂ρ := funext ih
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp]
      rw [this, (hd i a).fderiv]
      exact (ContinuousLinearEquiv.integral_comp_comm (X := T) (μ := ρ) (𝕜 := ℝ) (E := E →L[ℝ] E [×i]→L[ℝ] ℂ)
        (F := ContinuousMultilinearMap ℝ (fun _ : Fin (i + 1) => E) ℂ)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℂ).symm.toContinuousLinearEquiv _).symm
  refine ⟨contDiff_of_differentiable_iteratedFDeriv fun m _ => ?_, key⟩
  have : iteratedFDeriv ℝ m (fun a => ∫ t, f t a ∂ρ) = fun a => ∫ t, iteratedFDeriv ℝ m (f t) a ∂ρ := funext (key m)
  rw [this]
  exact fun a => (hd m a).differentiableAt
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em)
open RankinSelbergTheory.GodementJacquetTestFunction₂ (PullbackDensityMeasure haar_of archimedeanMatrixOf isOpenEmbedding_vI inverseDetDensityGL continuous_archimedeanJacobian zero_lt_jI archimedeanJacobian_mul LA measurable_LA LA_vI_eq_vI_mul archimedeanLeftMul_inv_cancel hJ mW InfinitePlaceMatrixSpace RR)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def hSI (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : ℝ := 1 + ‖fun i j : Fin n => (((fun w => (g.1 w).val i j, fun w => (g.2 w).val i j) : ArchimedeanCompletionProduct K))‖ +
  ‖fun i j : Fin n => (((fun w => ((g⁻¹).1 w).val i j, fun w => ((g⁻¹).2 w).val i j) : ArchimedeanCompletionProduct K))‖
theorem hS_eq (s : G K n) : hS s = hSI s.1 := rfl
theorem norm_det_le_factorial_mul_pow₂ {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin n) (Fin n) 𝕜) {B : ℝ} (h : ∀ a b, ‖M a b‖ ≤ B) (hB : 0 ≤ B) :
    ‖M.det‖ ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ B ^ n := fun σ _ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> simp only [one_smul, Units.neg_smul, norm_neg] <;>
    · rw [norm_prod]
      calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i : Fin n, B := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
        _ = B ^ n := by simp
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  simp [Fintype.card_perm]
theorem hSI_one (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : 1 ≤ hSI g := by
  unfold hSI; linarith [norm_nonneg (fun i j : Fin n => (((fun w => (g.1 w).val i j, fun w => (g.2 w).val i j) : ArchimedeanCompletionProduct K))),
    norm_nonneg (fun i j : Fin n => (((fun w => ((g⁻¹).1 w).val i j, fun w => ((g⁻¹).2 w).val i j) : ArchimedeanCompletionProduct K)))]
theorem ent_g (g : RankinSelbergTheory.ArchimedeanGL₃ K n) (a b) : ‖(((fun w => (g.1 w).val a b, fun w => (g.2 w).val a b) : ArchimedeanCompletionProduct K))‖ ≤ hSI g := by
  have h1 := norm_le_pi_norm ((fun i j : Fin n => (((fun w => (g.1 w).val i j, fun w => (g.2 w).val i j) : ArchimedeanCompletionProduct K))) a) b
  have h2 := norm_le_pi_norm (fun i j : Fin n => (((fun w => (g.1 w).val i j, fun w => (g.2 w).val i j) : ArchimedeanCompletionProduct K))) a
  unfold hSI
  linarith [norm_nonneg (fun i j : Fin n => (((fun w => ((g⁻¹).1 w).val i j, fun w => ((g⁻¹).2 w).val i j) : ArchimedeanCompletionProduct K)))]
theorem hSI_inv (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : hSI g⁻¹ = hSI g := by
  unfold hSI; rw [inv_inv]; ring
theorem inv_det {𝕜 : Type} [RCLike 𝕜] (x : GL (Fin n) 𝕜) : ‖x.val.det‖⁻¹ = ‖(x⁻¹).val.det‖ := by
  have e : (x⁻¹).val.det * x.val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  have h := congrArg norm e
  rw [norm_mul, norm_one] at h
  exact inv_eq_of_mul_eq_one_left h
theorem archimedeanJacobian_le_height_pow (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : inverseDetDensityGL g ≤ ((n.factorial : ℝ) * hSI g ^ n) ^ (n * Fintype.card (RP K) + 2 * n * Fintype.card (CP K)) := by
  set W := hSI g
  have W1 : 1 ≤ W := hSI_one g
  set P := (n.factorial : ℝ) * W ^ n with hP
  have P1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ W1)
  have eR : ∀ w, ‖((g.1 w)⁻¹).val.det‖ ≤ P := fun w => norm_det_le_factorial_mul_pow₂ _ (fun a b => by
    have := ent_g g⁻¹ a b
    rw [hSI_inv] at this
    exact (rk_1 _ w).trans this) (by linarith)
  have eC : ∀ w, ‖((g.2 w)⁻¹).val.det‖ ≤ P := fun w => norm_det_le_factorial_mul_pow₂ _ (fun a b => by
    have := ent_g g⁻¹ a b
    rw [hSI_inv] at this
    exact (rk_2 _ w).trans this) (by linarith)
  show (∏ w, (‖(g.1 w).val.det‖ ^ n)⁻¹) * ∏ w, (‖(g.2 w).val.det‖ ^ (2 * n))⁻¹ ≤ _
  have f1 : ∀ w ∈ (Finset.univ : Finset (RP K)), (‖(g.1 w).val.det‖ ^ n)⁻¹ ≤ P ^ n := fun w _ => by
    rw [← inv_pow, inv_det]; exact pow_le_pow_left₀ (norm_nonneg _) (eR w) _
  have f2 : ∀ w ∈ (Finset.univ : Finset (CP K)), (‖(g.2 w).val.det‖ ^ (2 * n))⁻¹ ≤ P ^ (2 * n) := fun w _ => by
    rw [← inv_pow, inv_det]; exact pow_le_pow_left₀ (norm_nonneg _) (eC w) _
  calc _ ≤ (∏ w : RP K, P ^ n) * ∏ w : CP K, P ^ (2 * n) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun w _ => by positivity) f1) (Finset.prod_le_prod₀ (fun w _ => by positivity) f2)
          (Finset.prod_nonneg fun w _ => by positivity) (Finset.prod_nonneg fun w _ => by positivity)
    _ = _ := by simp [Finset.prod_const, pow_add, pow_mul]
theorem hSI_cont : Continuous (hSI : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ) := by
  have c1 : ∀ w i j, Continuous fun g : RankinSelbergTheory.ArchimedeanGL₃ K n => (g.1 w).val i j := fun w i j =>
    (Units.continuous_val.matrix_elem i j).comp ((continuous_apply w).comp continuous_fst)
  have c2 : ∀ w i j, Continuous fun g : RankinSelbergTheory.ArchimedeanGL₃ K n => (g.2 w).val i j := fun w i j =>
    (Units.continuous_val.matrix_elem i j).comp ((continuous_apply w).comp continuous_snd)
  unfold hSI
  refine (continuous_const.add (continuous_norm.comp ?_)).add (continuous_norm.comp ?_)
  · exact continuous_pi fun i => continuous_pi fun j => (continuous_pi fun w => c1 w i j).prodMk (continuous_pi fun w => c2 w i j)
  · exact continuous_pi fun i => continuous_pi fun j => (continuous_pi fun w => (c1 w i j).comp continuous_inv).prodMk
      (continuous_pi fun w => (c2 w i j).comp continuous_inv)
instance lgI : SimpleTraceFormula.LG (RankinSelbergTheory.ArchimedeanGL₃ K n) := { toBorelSpace := inferInstance }
theorem norm_vI_le_hSI (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : ‖archimedeanMatrixOf g‖ ≤ hSI g := by
  have W0 : 0 ≤ hSI g := zero_le_one.trans (hSI_one g)
  refine max_le ((pi_norm_le_iff_of_nonneg W0).2 fun w => (pi_norm_le_iff_of_nonneg W0).2 fun a => (pi_norm_le_iff_of_nonneg W0).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg W0).2 fun w => (pi_norm_le_iff_of_nonneg W0).2 fun a => (pi_norm_le_iff_of_nonneg W0).2 fun b => ?_)
  · exact (rk_1 _ w).trans (ent_g g a b)
  · exact (rk_2 _ w).trans (ent_g g a b)
theorem h2I : ∃ R : ℕ, ∀ (m : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) [m.IsHaarMeasure], ∫⁻ g, ENNReal.ofReal (hSI g ^ (-(R : ℝ))) ∂m < ⊤ := by
  set e := n * Fintype.card (RP K) + 2 * n * Fintype.card (CP K)
  set d := Module.finrank ℝ (InfinitePlaceMatrixSpace K n) + 1 with hd
  refine ⟨n * e + d, fun m _ => ?_⟩
  have hH : (PullbackDensityMeasure (mW K n) (archimedeanMatrixOf : RankinSelbergTheory.ArchimedeanGL₃ K n → InfinitePlaceMatrixSpace K n) inverseDetDensityGL).IsHaarMeasure :=
    haar_of isOpenEmbedding_vI continuous_archimedeanJacobian zero_lt_jI archimedeanJacobian_mul measurable_LA LA_vI_eq_vI_mul archimedeanLeftMul_inv_cancel hJ
  set H := PullbackDensityMeasure (mW K n) (archimedeanMatrixOf : RankinSelbergTheory.ArchimedeanGL₃ K n → InfinitePlaceMatrixSpace K n) inverseDetDensityGL with hHd
  have em := Measure.isMulLeftInvariant_eq_smul m H
  set C : ℝ := (n.factorial : ℝ) ^ e * 2 ^ d with hC
  have C0 : 0 ≤ C := by positivity
  let ψ : InfinitePlaceMatrixSpace K n → ℝ≥0∞ := fun x => ENNReal.ofReal (C * (1 + ‖x‖) ^ (-(d : ℝ)))
  have hψ : ∫⁻ x, ψ x ∂mW K n < ⊤ := by
    have := (integrable_one_add_norm (E := InfinitePlaceMatrixSpace K n) (μ := mW K n) (r := d) (by rw [hd]; push_cast; linarith)).const_mul C
    exact this.lintegral_lt_top
  have mw : Measurable fun g : RankinSelbergTheory.ArchimedeanGL₃ K n => ENNReal.ofReal (inverseDetDensityGL g) := continuous_archimedeanJacobian.measurable.ennreal_ofReal
  have mh : Measurable fun g : RankinSelbergTheory.ArchimedeanGL₃ K n => ENNReal.ofReal (hSI g ^ (-((n * e + d : ℕ) : ℝ))) :=
    (hSI_cont.measurable.pow_const _).ennreal_ofReal
  have bd : ∀ g : RankinSelbergTheory.ArchimedeanGL₃ K n, ENNReal.ofReal (inverseDetDensityGL g) * ENNReal.ofReal (hSI g ^ (-((n * e + d : ℕ) : ℝ))) ≤ ψ (archimedeanMatrixOf g) := fun g => by
    rw [← ENNReal.ofReal_mul (zero_lt_jI g).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have W1 := hSI_one g
    have x1 : 1 + ‖archimedeanMatrixOf g‖ ≤ 2 * hSI g := by linarith [norm_vI_le_hSI g]
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
    have a1 : (1 + ‖archimedeanMatrixOf g‖) ^ d ≤ (2 * hSI g) ^ d := pow_le_pow_left₀ (by positivity) x1 d
    have a2 : ((2 * hSI g) ^ d)⁻¹ ≤ ((1 + ‖archimedeanMatrixOf g‖) ^ d)⁻¹ := inv_anti₀ (by positivity) a1
    have w0 : hSI g ≠ 0 := by linarith
    calc inverseDetDensityGL g * (hSI g ^ (n * e + d))⁻¹ ≤ ((n.factorial : ℝ) * hSI g ^ n) ^ e * (hSI g ^ (n * e + d))⁻¹ := by
          gcongr; exact archimedeanJacobian_le_height_pow g
      _ = C * ((2 * hSI g) ^ d)⁻¹ := by
          rw [hC, mul_pow, mul_pow, ← pow_mul, pow_add]; field_simp; ring
      _ ≤ C * ((1 + ‖archimedeanMatrixOf g‖) ^ d)⁻¹ := by gcongr
  have he := (isOpenEmbedding_vI (K := K) (n := n)).measurableEmbedding
  have s1 : ∫⁻ g, ENNReal.ofReal (hSI g ^ (-((n * e + d : ℕ) : ℝ))) ∂H ≤ ∫⁻ x, ψ x ∂mW K n := by
    rw [hHd, PullbackDensityMeasure, lintegral_withDensity_eq_lintegral_mul _ mw mh]
    calc _ ≤ ∫⁻ g, ψ (archimedeanMatrixOf g) ∂(mW K n).comap archimedeanMatrixOf := lintegral_mono fun g => bd g
      _ = ∫⁻ x, ψ x ∂((mW K n).comap archimedeanMatrixOf).map archimedeanMatrixOf := (he.lintegral_map _).symm
      _ ≤ _ := by rw [he.map_comap]; exact lintegral_mono' Measure.restrict_le_self le_rfl
  rw [em, lintegral_smul_measure]
  exact ENNReal.mul_lt_top (by simp) (s1.trans_lt hψ)
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
section nr
variable {R : Type} [NormedCommRing R]
theorem mat3 {n : ℕ} {P Q S : Matrix (Fin n) (Fin n) R} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hP : ∀ a b, ‖P a b‖ ≤ B) (hQ : ∀ a b, ‖Q a b‖ ≤ C)
    (hS : ∀ a b, ‖S a b‖ ≤ B) (a b) : ‖(P * Q * S) a b‖ ≤ (n : ℝ) ^ 2 * B ^ 2 * C := by
  have h1 : ∀ a c, ‖(P * Q) a c‖ ≤ n * (B * C) := fun a c => by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * C) fun d _ =>
      (norm_mul_le _ _).trans (mul_le_mul (hP _ _) (hQ _ _) (norm_nonneg _) hB)).trans (by simp))
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * (B * C) * B) fun d _ =>
    (norm_mul_le _ _).trans (mul_le_mul (h1 _ _) (hS _ _) (norm_nonneg _) (by positivity))).trans (le_of_eq ?_))
  simp; ring
theorem p_bd {a b : Rˣ} {x : GL (Fin (j + 1)) R} {p : X R j} {B Y : ℝ} (hB : 1 ≤ B) (hY : 1 ≤ Y) (h1 : ∀ c d, ‖x.val c d‖ ≤ B)
    (h2 : ∀ c d, ‖(x⁻¹).val c d‖ ≤ B) (hq : ∀ i, ‖act x (yd a b p) i‖ ≤ Y) (i) :
    ‖p i‖ ≤ (1 + ‖b.val‖) * (1 + ‖(a⁻¹).val‖) * (((j + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * Y) ^ 2 := by
  set Z := ((j + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * Y with hZ
  have Z1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) (one_le_pow₀ hB)) hY
  have hq' : ∀ c d, ‖mt (act x (yd a b p)) c d‖ ≤ Y := fun c d => hq (.inl (c, d))
  have hM : ∀ c d, ‖mt (yd a b p) c d‖ ≤ Z := fun c d => by
    have := mat3 (by linarith) (by linarith) h1 hq' h2 c d
    rwa [conj_mt_act_yd x a b p] at this
  have b0 := norm_nonneg b.val
  have a0 := norm_nonneg (a⁻¹).val
  have cl_e : ∀ r, cl p r = mt (yd a b p) r.castSucc (Fin.last j) * b.val := fun r => by
    rw [mt_yd_castSucc_last, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have Zs : Z ≤ Z ^ 2 := by nlinarith
  have c1 : 1 ≤ (1 + ‖b.val‖) * (1 + ‖(a⁻¹).val‖) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have cb : ∀ r, ‖cl p r‖ ≤ Z * ‖b.val‖ := fun r => by
    rw [cl_e]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM _ _) b0)
  have rb : ∀ c, ‖rw p c‖ ≤ Z := fun c => by rw [← mt_yd_last_castSucc a b p]; exact hM _ _
  rcases i with ⟨r, c⟩ | r | r
  · have e : mt p r c = mt (yd a b p) r.castSucc c.castSucc - cl p r * rw p c * (a⁻¹).val := by rw [mt_yd_castSucc_castSucc]; ring
    show ‖mt p r c‖ ≤ _
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have t1 : ‖cl p r * rw p c * (a⁻¹).val‖ ≤ Z * ‖b.val‖ * Z * ‖(a⁻¹).val‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul (cb r) (rb c) (norm_nonneg _) (by positivity))) a0)
    have t2 := hM r.castSucc c.castSucc
    nlinarith [mul_nonneg b0 a0, mul_nonneg (mul_nonneg b0 a0) (sq_nonneg Z)]
  · show ‖rw p r‖ ≤ _
    refine (rb r).trans (Zs.trans ?_)
    nlinarith [sq_nonneg Z]
  · show ‖cl p r‖ ≤ _
    refine (cb r).trans ?_
    have : ‖b.val‖ ≤ (1 + ‖b.val‖) * (1 + ‖(a⁻¹).val‖) := by nlinarith
    calc Z * ‖b.val‖ ≤ Z ^ 2 * ((1 + ‖b.val‖) * (1 + ‖(a⁻¹).val‖)) := mul_le_mul Zs this b0 (by positivity)
      _ = _ := by ring
end nr
abbrev xI {n : ℕ} (s : G K n) : GL (Fin n) (ArchimedeanCompletionProduct K) := GeneralLinearGroup.map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG s)
abbrev uI (a : (AdeleRingProduct K)ˣ) : (ArchimedeanCompletionProduct K)ˣ := Units.map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)).toMonoidHom a
abbrev uF (a : (AdeleRingProduct K)ˣ) : (FiniteAdeles₄ K)ˣ := Units.map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)).toMonoidHom a
theorem inf_q (s : G K (j + 1)) (a b : (AdeleRingProduct K)ˣ) (p : X (AdeleRingProduct K) j) :
    RankinSelbergTheory.inf (act (jG s) (yd a b p)) = act (xI s) (yd (uI a) (uI b) (RankinSelbergTheory.inf p)) := by
  have := act_map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG s) (yd a b p)
  rw [mX_yd_eq_yd_map] at this
  exact this
theorem fin_q (s : G K (j + 1)) (a b : (AdeleRingProduct K)ˣ) (p : X (AdeleRingProduct K) j) :
    RankinSelbergTheory.fin (act (jG s) (yd a b p)) = act s.2 (yd (uF a) (uF b) (RankinSelbergTheory.fin p)) := by
  have := act_map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG s) (yd a b p)
  rw [mX_yd_eq_yd_map] at this
  rw [show s.2 = GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG s) from (map_snd_jG s).symm]
  exact this
theorem xI_le {n : ℕ} (s : G K n) (a b) : ‖(xI s).val a b‖ ≤ hS s := by
  have h1 : ‖((jG s).val a b).1‖ ≤ ‖fun j => ((jG s).val a j).1‖ := norm_le_pi_norm (fun j => ((jG s).val a j).1) b
  have h2 := norm_le_pi_norm (fun i j : Fin n => ((jG s).val i j).1) a
  show ‖((jG s).val a b).1‖ ≤ _
  unfold hS
  linarith [norm_nonneg (fun i j : Fin n => ((jG s⁻¹).val i j).1)]
theorem xI_inv {n : ℕ} (s : G K n) : (xI s)⁻¹ = xI s⁻¹ := by
  show _ = GeneralLinearGroup.map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG s⁻¹)
  rw [map_inv, map_inv]
theorem hS_inv {n : ℕ} (s : G K n) : hS s⁻¹ = hS s := by
  unfold hS; rw [inv_inv]; ring
theorem xIi_le {n : ℕ} (s : G K n) (a b) : ‖((xI s)⁻¹).val a b‖ ≤ hS s := by
  rw [xI_inv, ← hS_inv s]; exact xI_le _ a b
theorem hS_one {n : ℕ} (s : G K n) : 1 ≤ hS s := hSI_one s.1
theorem hS_q {s : G K (j + 1)} (hs : s ∈ AdelicCutoffSet K j) (a b : (AdeleRingProduct K)ˣ) (p : X (AdeleRingProduct K) j) :
    hS s ≤ (1 + 2 * (((j : ℝ) + 1) ^ 4 * 2 ^ 4)) * ((1 + ‖((b⁻¹ : (AdeleRingProduct K)ˣ).val).1‖) * (1 + ‖RankinSelbergTheory.inf (act (jG s) (yd a b p))‖)) ^ 2 := by
  set Y := 1 + ‖RankinSelbergTheory.inf (act (jG s) (yd a b p))‖ with hY
  set C := 1 + ‖((b⁻¹ : (AdeleRingProduct K)ˣ).val).1‖ with hC
  have Y1 : 1 ≤ Y := by linarith [norm_nonneg (RankinSelbergTheory.inf (act (jG s) (yd a b p)))]
  have C1 : 1 ≤ C := by linarith [norm_nonneg ((b⁻¹ : (AdeleRingProduct K)ˣ).val).1]
  have cm : ∀ i, ‖(act (jG s) (yd a b p) i).1‖ ≤ Y := fun i => by
    have := norm_le_pi_norm (RankinSelbergTheory.inf (act (jG s) (yd a b p))) i
    exact this.trans (by linarith)
  have t := height_le_of_last_row_col hs (Y := C * Y) (one_le_mul_of_one_le_of_one_le C1 Y1) (fun c => by
      rw [← rw_q (jG s) a b p c]
      exact (cm _).trans (by nlinarith)) (fun c => by
      have e : (jG s⁻¹).val c (Fin.last j) = (b⁻¹ : (AdeleRingProduct K)ˣ).val * cl (act (jG s) (yd a b p)) c := by
        rw [cl_q, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, map_inv]
      rw [e, Prod.fst_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul (by linarith) (cm _) (norm_nonneg _) (by linarith)))
  refine t.trans (le_of_eq (by ring))
theorem p_q {s : G K (j + 1)} (a b : (AdeleRingProduct K)ˣ) (p : X (AdeleRingProduct K) j) :
    1 + ‖RankinSelbergTheory.inf p‖ ≤ 1 + (1 + ‖(uI b).val‖) * (1 + ‖((uI a)⁻¹).val‖) * (((j + 1 : ℕ) : ℝ) ^ 2 * hS s ^ 2 * (1 + ‖RankinSelbergTheory.inf (act (jG s) (yd a b p))‖)) ^ 2 := by
  have Y0 := norm_nonneg (RankinSelbergTheory.inf (act (jG s) (yd a b p)))
  have := fun i => p_bd (a := uI a) (b := uI b) (x := xI s) (p := RankinSelbergTheory.inf p) (B := hS s) (Y := 1 + ‖RankinSelbergTheory.inf (act (jG s) (yd a b p))‖)
    (hS_one s) (by linarith) (xI_le s) (xIi_le s) (fun i => by
      rw [← inf_q]; exact (norm_le_pi_norm _ i).trans (by linarith)) i
  have h := (pi_norm_le_iff_of_nonneg (by positivity)).2 this
  linarith
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
section topo
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {n j : ℕ}
theorem act_gen {Y : Type} [TopologicalSpace Y] {f : Y → GL (Fin n) A} {g : Y → X A n} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => act (f y) (g y) := by
  have cm : Continuous fun p : X A n => mt p := continuous_matrix fun a b => continuous_apply _
  have cr : Continuous fun p : X A n => rw p := continuous_pi fun a => continuous_apply _
  have cc : Continuous fun p : X A n => cl p := continuous_pi fun a => continuous_apply _
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact (((Units.continuous_coe_inv.comp hf).matrix_mul (cm.comp hg)).matrix_mul
      (Units.continuous_val.comp hf)).matrix_elem a b
  · exact (continuous_apply a).comp ((cr.comp hg).matrix_vecMul (Units.continuous_val.comp hf))
  · exact (continuous_apply a).comp ((Units.continuous_coe_inv.comp hf).matrix_mulVec (cc.comp hg))
theorem continuous_yd (a b : Aˣ) : Continuous fun p : X A j => yd a b p := by
  have pa : ∀ i, Continuous fun p : X A j => p i := fun i => continuous_apply i
  refine continuous_pi fun i => ?_
  rcases i with ⟨r, s⟩ | r | r
  · show Continuous fun p : X A j => mt (yd a b p) r s
    induction r using Fin.lastCases with
    | last =>
      induction s using Fin.lastCases with
      | last => simp only [mt_yd_last_last]; exact continuous_const
      | cast s => simp only [mt_yd_last_castSucc]; exact continuous_apply _
    | cast r =>
      induction s using Fin.lastCases with
      | last => simp only [mt_yd_castSucc_last]; exact (pa (.inr (.inr r))).mul continuous_const
      | cast s => simp only [mt_yd_castSucc_castSucc]; exact (pa (.inl (r, s))).add (((pa (.inr (.inr r))).mul (pa (.inr (.inl s)))).mul continuous_const)
  · exact continuous_const
  · exact continuous_const
theorem act_c1 (y : X A n) : Continuous fun x : GL (Fin n) A => act x y := act_gen continuous_id continuous_const
theorem act_c2 (a b : Aˣ) : Continuous fun w : GL (Fin (j + 1)) A × X A j => act w.1 (yd a b w.2) :=
  act_gen continuous_fst ((continuous_yd a b).comp continuous_snd)
theorem act_c3 (y : X A n) : Continuous fun w : GL (Fin n) A × X A j => act w.1 y := act_gen continuous_fst continuous_const
end topo
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
instance lgV (v : Pl K) (n : ℕ) : SimpleTraceFormula.LG (GLv (Fin n) v) := SimpleTraceFormula.Soft.locallyCompactGroup_localGL v
def mV (v : Pl K) (n : ℕ) : Measure (GLv (Fin n) v) := Measure.haar
instance (n : ℕ) : (mV v n).IsHaarMeasure := by unfold mV; infer_instance
def localSectionMeasure (v : Pl K) (j : ℕ) : Measure (GLv (Fin (j + 1)) v) := (mV v (j + 1)).restrict (FinitePlaceCutoffSet v j)
def m0 (v : Pl K) (j : ℕ) : Measure (GLv (Fin j) v) := Measure.haarMeasure
  ⟨⟨(SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GLv (Fin j) v))⁻¹, SymplecticTransfer.integralGLSubgroup_compact.inv⟩, by
    rw [(SymplecticTransfer.integralGLSubgroup_open.inv).interior_eq]; exact ⟨1, by simp⟩⟩
instance : (m0 v j).IsHaarMeasure := by unfold m0; infer_instance
theorem m0_one : m0 v j (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GLv (Fin j) v))⁻¹ = 1 := Measure.haarMeasure_self
theorem exists_section_finitePlaceCutoffSet (x : GLv (Fin (j + 1)) v) : ∃ h₀, ∀ h, (E h)⁻¹ * x ∈ FinitePlaceCutoffSet v j ↔ h⁻¹ * h₀ ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GLv (Fin j) v)) := by
  obtain ⟨k, hk, hu⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_exists_integralGL_mul_upperTriangular x
  obtain ⟨h', t, ht, e⟩ := exists_dec (x * k) hu
  refine ⟨h', fun h => inv_mul_mem_cutoff_iff (fun ω hω c hc => mul_mem hω hc) mem_integralGL_of_factor ht (inv_mem hk) ?_ h⟩
  rw [← e]; group
theorem lintegral_eq_local_section_formula (f : GLv (Fin (j + 1)) v → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂mV v (j + 1) = ∫⁻ h, ∫⁻ s, f (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ h * s) ∂localSectionMeasure v j ∂m0 v j := by
  have := sec_abs (mV v (j + 1)) (m0 v j) (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb j.le_succ) E_cont isClosed_SV.measurableSet (Ω := (SymplecticTransfer.IntegralGLSubgroup v (Fin j) : Set (GLv (Fin j) v)))
    (by rw [m0_one]; exact one_ne_zero) (by rw [m0_one]; exact ENNReal.one_ne_top) exists_section_finitePlaceCutoffSet f hf
  rw [m0_one, inv_one, one_smul] at this
  exact this
def BoundedEntryMatrices (v : Pl K) (n : ℕ) (Cc : ℝ) : Set (GLv (Fin n) v) := (fun g : GLv (Fin n) v => ((g.val, (g⁻¹).val) : Matrix _ _ _ × Matrix _ _ _)) ⁻¹'
    ({m | ∀ c d, m c d ∈ Metric.closedBall (0 : Fv K v) Cc} ×ˢ {m | ∀ c d, m c d ∈ Metric.closedBall (0 : Fv K v) Cc})
theorem isCompact_Zs (n : ℕ) (Cc : ℝ) : IsCompact (BoundedEntryMatrices v n Cc) := SymplecticTransfer.gl_closedEmb.isCompact_preimage ((LocalHarmonicAnalysis.Red.ent_cpt (isCompact_closedBall _ _)).prod
    (LocalHarmonicAnalysis.Red.ent_cpt (isCompact_closedBall _ _)))
theorem norm_entry_le_of_mem_Zs {n : ℕ} {Cc : ℝ} {s : GLv (Fin n) v} (hs : s ∈ BoundedEntryMatrices v n Cc) : (∀ c d, ‖s.val c d‖ ≤ Cc) ∧ ∀ c d, ‖(s⁻¹).val c d‖ ≤ Cc :=
  ⟨fun c d => mem_closedBall_zero_iff.1 (hs.1 c d), fun c d => mem_closedBall_zero_iff.1 (hs.2 c d)⟩
theorem key_s {a b : (Fv K v)ˣ} {B : ℝ} (B1 : 1 ≤ B) {s : GLv (Fin (j + 1)) v} (hs : s ∈ FinitePlaceCutoffSet v j) {p : X (Fv K v) j}
    (hq : ∀ i, ‖act s (yd a b p) i‖ ≤ B) : s ∈ BoundedEntryMatrices v (j + 1) (B * ((1 + ‖(b⁻¹).val‖) * B)) := by
  obtain ⟨ω, hω, t, ht, k, hk, e⟩ := hs
  have A1 : 1 ≤ (1 + ‖(b⁻¹).val‖) * B := one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg (b⁻¹).val]) B1
  have := size_entries_and_inverse_le (sz_v v j) le_rfl B1 A1 ht (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hω).1 a b) (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hω).2 a b)
    (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 a b) (fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2 a b) e
    (fun c => by rw [← rw_q s a b p c]; exact hq (.inr (.inl c))) (fun c => by
      have e2 : (s⁻¹).val c (Fin.last j) = (b⁻¹).val * cl (act s (yd a b p)) c := by
        rw [cl_q, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [e2]
      exact (norm_mul_le _ _).trans (mul_le_mul (by linarith) (hq (.inr (.inr c))) (norm_nonneg _) (by positivity)))
  simp only [one_pow, one_mul] at this
  exact ⟨fun c d => mem_closedBall_zero_iff.2 (this.1 c d), fun c d => mem_closedBall_zero_iff.2 (this.2 c d)⟩
theorem lc_part (C : UnitaryIdeleCharacterPair K) (a b : (Fv K v)ˣ) {g : X (Fv K v) (j + 1) → ℂ} (hg : IsLocallyConstant g) {Z : Set (GLv (Fin (j + 1)) v)} (Zc : IsCompact Z)
    (key : ∀ s ∈ FinitePlaceCutoffSet v j, ∀ p, g (act s (yd a b p)) ≠ 0 → s ∈ Z) : IsLocallyConstant (localDescent C (localSectionMeasure v j) a b g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
  have c1 : Continuous fun w : GLv (Fin (j + 1)) v × X (Fv K v) j => act w.1 (yd a b w.2) := act_c2 a b
  have c2 : Continuous fun w : GLv (Fin (j + 1)) v × X (Fv K v) j => act w.1 (yd a b p₀) := act_c3 _
  have lc : IsLocallyConstant fun w : GLv (Fin (j + 1)) v × X (Fv K v) j => g (act w.1 (yd a b w.2)) - g (act w.1 (yd a b p₀)) :=
    (hg.comp_continuous c1).sub (hg.comp_continuous c2)
  obtain ⟨u, w, hu, hw, hZu, hpw, huw⟩ := generalized_tube_lemma Zc (isCompact_singleton (x := p₀)) (lc.isOpen_fiber 0) (fun x hx => by
    obtain ⟨h1, h2⟩ := hx
    rw [mem_singleton_iff] at h2
    show g (act x.1 (yd a b x.2)) - g (act x.1 (yd a b p₀)) = 0
    rw [h2, sub_self])
  filter_upwards [hw.mem_nhds (hpw rfl)] with p hp
  refine setIntegral_congr_fun isClosed_SV.measurableSet fun s hs => ?_
  have e : g (act s (yd a b p)) = g (act s (yd a b p₀)) := by
    by_cases hz : s ∈ Z
    · have h1 := huw (mk_mem_prod (hZu hz) hp)
      have h2 : g (act s (yd a b p)) - g (act s (yd a b p₀)) = 0 := h1
      exact sub_eq_zero.1 h2
    · have z1 : g (act s (yd a b p)) = 0 := by_contra fun h => hz (key s hs _ h)
      have z2 : g (act s (yd a b p₀)) = 0 := by_contra fun h => hz (key s hs _ h)
      rw [z1, z2]
  show g (act s (yd a b p)) * localDetCharacterRatio C s = g (act s (yd a b p₀)) * localDetCharacterRatio C s
  rw [e]
theorem int_part (a b : (Fv K v)ˣ) {g : X (Fv K v) (j + 1) → ℂ} (cg : Continuous g) {Z : Set (GLv (Fin (j + 1)) v)} (Zc : IsCompact Z)
    (key : ∀ s ∈ FinitePlaceCutoffSet v j, ∀ p, g (act s (yd a b p)) ≠ 0 → s ∈ Z) (p) : Integrable (fun s => g (act s (yd a b p))) (localSectionMeasure v j) := by
  have cs : Continuous fun s : GLv (Fin (j + 1)) v => act s (yd a b p) := act_c1 _
  have hi : IntegrableOn (fun s => g (act s (yd a b p))) Z (mV v (j + 1)) :=
    (cg.comp cs).continuousOn.integrableOn_compact Zc
  refine (((hi.integrable_indicator Zc.measurableSet).restrict (s := FinitePlaceCutoffSet v j))).congr ?_
  refine (ae_restrict_iff' isClosed_SV.measurableSet).2 (Eventually.of_forall fun s hs => ?_)
  by_cases hz : s ∈ Z
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]; exact (by_contra fun h => hz (key s hs _ h)).symm
theorem cs_part (C : UnitaryIdeleCharacterPair K) (a b : (Fv K v)ˣ) {g : X (Fv K v) (j + 1) → ℂ} {B Cc : ℝ} (B1 : 1 ≤ B) (Cc1 : 1 ≤ Cc)
    (Bq : ∀ q, g q ≠ 0 → ∀ i, ‖q i‖ ≤ B) (key : ∀ s ∈ FinitePlaceCutoffSet v j, ∀ p, g (act s (yd a b p)) ≠ 0 → s ∈ BoundedEntryMatrices v (j + 1) Cc) :
    HasCompactSupport (localDescent C (localSectionMeasure v j) a b g) := by
  have P0 : ∀ p, localDescent C (localSectionMeasure v j) a b g p ≠ 0 → ∀ i, ‖p i‖ ≤ (1 + ‖b.val‖) * (1 + ‖(a⁻¹).val‖) * (((j + 1 : ℕ) : ℝ) ^ 2 * Cc ^ 2 * B) ^ 2 := fun p hp i => by
    have : ∃ s ∈ FinitePlaceCutoffSet v j, g (act s (yd a b p)) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hp (setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [hn s hs, zero_mul])
    obtain ⟨s, hs, hq⟩ := this
    have hz := norm_entry_le_of_mem_Zs (key s hs p hq)
    exact p_bd Cc1 B1 hz.1 hz.2 (Bq _ hq) i
  refine HasCompactSupport.intro (isCompact_closedBall (0 : X (Fv K v) j) ((1 + ‖b.val‖) * (1 + ‖(a⁻¹).val‖) * (((j + 1 : ℕ) : ℝ) ^ 2 * Cc ^ 2 * B) ^ 2)) fun p hp => ?_
  by_contra hn
  exact hp (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 (P0 p hn)))
theorem lcc_localDescent_sectionMeasure (C : UnitaryIdeleCharacterPair K) (a b : (Fv K v)ˣ) (g : X (Fv K v) (j + 1) → ℂ) (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (localDescent C (localSectionMeasure v j) a b g) ∧ ∀ p, Integrable (fun s => g (act s (yd a b p))) (localSectionMeasure v j) := by
  obtain ⟨r, hr⟩ := hg.2.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ : ∃ B, B = max r 1 := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; exact le_max_right _ _
  have Bq : ∀ q, g q ≠ 0 → ∀ i, ‖q i‖ ≤ B := fun q hq i => (norm_le_pi_norm q i).trans (by
    have := hr (subset_tsupport g hq)
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (by rw [hB]; exact le_max_left _ _))
  have Cc1 : 1 ≤ B * ((1 + ‖(b⁻¹).val‖) * B) := one_le_mul_of_one_le_of_one_le B1
    (one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg (b⁻¹).val]) B1)
  have key : ∀ s ∈ FinitePlaceCutoffSet v j, ∀ p, g (act s (yd a b p)) ≠ 0 → s ∈ BoundedEntryMatrices v (j + 1) (B * ((1 + ‖(b⁻¹).val‖) * B)) :=
    fun s hs p hq => key_s B1 hs (Bq _ hq)
  exact ⟨⟨lc_part C a b hg.1 (isCompact_Zs _ _) key, cs_part C a b B1 Cc1 Bq key⟩, int_part a b hg.1.continuous (isCompact_Zs _ _) key⟩
theorem secL_nuV (v : Pl K) (j : ℕ) : IsLocalSectionMeasure (localSectionMeasure v j) := by
  refine ⟨?_, ⟨mV v (j + 1), m0 v j, inferInstance, inferInstance, lintegral_eq_local_section_formula⟩, fun C a b g hg => lcc_localDescent_sectionMeasure C a b g hg⟩
  have : SFinite (mV v (j + 1)) := sfinite_of_isHaarMeasure _
  unfold localSectionMeasure; infer_instance
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
def HasDenominator₂ (N : ℕ) (x : FiniteAdeles₄ K) : Prop := (N : FiniteAdeles₄ K) * x ∈ IntegralFiniteAdeles₃ K
def MemFractionalLattice (L E : ℕ) (x : FiniteAdeles₄ K) : Prop := ∃ y, x = (L : FiniteAdeles₄ K) * y ∧ (E : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K
theorem HasDenominator₂.mono {N M : ℕ} {x : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (d : N ∣ M) : HasDenominator₂ M x := by
  obtain ⟨c, rfl⟩ := d
  have : ((N * c : ℕ) : FiniteAdeles₄ K) * x = (c : FiniteAdeles₄ K) * ((N : FiniteAdeles₄ K) * x) := by push_cast; ring
  unfold HasDenominator₂; rw [this]; exact mul_mem (natCast_mem _ c) h
theorem HasDenominator₂.mul {N M : ℕ} {x y : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (h' : HasDenominator₂ M y) : HasDenominator₂ (N * M) (x * y) := by
  have : ((N * M : ℕ) : FiniteAdeles₄ K) * (x * y) = ((N : FiniteAdeles₄ K) * x) * ((M : FiniteAdeles₄ K) * y) := by push_cast; ring
  unfold HasDenominator₂; rw [this]; exact mul_mem h h'
theorem HasDenominator₂.add {N : ℕ} {x y : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (h' : HasDenominator₂ N y) : HasDenominator₂ N (x + y) := by
  unfold HasDenominator₂; rw [mul_add]; exact add_mem h h'
theorem HasDenominator₂.sub {N : ℕ} {x y : FiniteAdeles₄ K} (h : HasDenominator₂ N x) (h' : HasDenominator₂ N y) : HasDenominator₂ N (x - y) := by
  unfold HasDenominator₂; rw [mul_sub]; exact sub_mem h h'
theorem HasDenominator₂.sum {ι : Type} {N : ℕ} (s : Finset ι) {f : ι → FiniteAdeles₄ K} (h : ∀ i ∈ s, HasDenominator₂ N (f i)) : HasDenominator₂ N (∑ i ∈ s, f i) := by
  unfold HasDenominator₂; rw [Finset.mul_sum]; exact sum_mem h
theorem dn_one {x : FiniteAdeles₄ K} (h : x ∈ IntegralFiniteAdeles₃ K) : HasDenominator₂ 1 x := by unfold HasDenominator₂; simpa using h
theorem HasDenominator₂.int {N : ℕ} {x : FiniteAdeles₄ K} (h : x ∈ IntegralFiniteAdeles₃ K) : HasDenominator₂ N x := (dn_one h).mono (one_dvd _)
theorem MemFractionalLattice.zero (L E : ℕ) : MemFractionalLattice (K := K) L E 0 := ⟨0, by simp, by simp⟩
theorem MemFractionalLattice.add {L E : ℕ} {x y : FiniteAdeles₄ K} (h : MemFractionalLattice L E x) (h' : MemFractionalLattice L E y) : MemFractionalLattice L E (x + y) := by
  obtain ⟨a, rfl, ha⟩ := h; obtain ⟨b, rfl, hb⟩ := h'
  exact ⟨a + b, by ring, by rw [mul_add]; exact add_mem ha hb⟩
theorem MemFractionalLattice.mono {L E M : ℕ} {x : FiniteAdeles₄ K} (h : MemFractionalLattice L E x) (d : E ∣ M) : MemFractionalLattice L M x := by
  obtain ⟨a, rfl, ha⟩ := h
  exact ⟨a, rfl, HasDenominator₂.mono (N := E) ha d⟩
theorem MemFractionalLattice.mulR {L E N : ℕ} {x z : FiniteAdeles₄ K} (h : MemFractionalLattice L E x) (h' : HasDenominator₂ N z) : MemFractionalLattice L (E * N) (x * z) := by
  obtain ⟨a, rfl, ha⟩ := h
  exact ⟨a * z, by ring, HasDenominator₂.mul (N := E) ha h'⟩
theorem MemFractionalLattice.mulL {L E N : ℕ} {x z : FiniteAdeles₄ K} (h : MemFractionalLattice L E x) (h' : HasDenominator₂ N z) : MemFractionalLattice L (E * N) (z * x) := by
  rw [mul_comm z x]; exact h.mulR h'
theorem MemFractionalLattice.sum {ι : Type} {L E : ℕ} (s : Finset ι) {f : ι → FiniteAdeles₄ K} (h : ∀ i ∈ s, MemFractionalLattice L E (f i)) : MemFractionalLattice L E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemFractionalLattice.zero L E
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
def HasDenominatorWithInverse (ℓ : ℕ) (x : GL (Fin (j + 1)) (FiniteAdeles₄ K)) : Prop := ∀ a b, HasDenominator₂ ℓ (x.val a b) ∧ HasDenominator₂ ℓ ((x⁻¹).val a b)
theorem bounded_denominator_of_act {x : GL (Fin (j + 1)) (FiniteAdeles₄ K)} (hx : x ∈ FiniteAdelicCutoffSet K j) {a b : (FiniteAdeles₄ K)ˣ} {p : X (FiniteAdeles₄ K) j} {L ℓ : ℕ} (hL : 0 < L) (hℓ : 0 < ℓ)
    (hb : HasDenominator₂ ℓ (b⁻¹ : (FiniteAdeles₄ K)ˣ).val) (hq : ∀ i, HasDenominator₂ L (act x (yd a b p) i)) : HasDenominatorWithInverse ((L * ℓ) * (L * ℓ)) x := by
  have h1 : ∀ c, ((L * ℓ : ℕ) : FiniteAdeles₄ K) * x.val (Fin.last j) c ∈ IntegralFiniteAdeles₃ K := fun c => by
    rw [← rw_q x a b p c]
    exact HasDenominator₂.mono (hq (.inr (.inl c))) (dvd_mul_right _ _)
  have h2 : ∀ c, ((L * ℓ : ℕ) : FiniteAdeles₄ K) * (x⁻¹).val c (Fin.last j) ∈ IntegralFiniteAdeles₃ K := fun c => by
    have e : (x⁻¹).val c (Fin.last j) = cl (act x (yd a b p)) c * (b⁻¹ : (FiniteAdeles₄ K)ˣ).val := by
      rw [cl_q, mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [e]
    exact HasDenominator₂.mul (hq (.inr (.inr c))) hb
  have := sq_mul_entries_mem_integral hx (Nat.mul_pos hL hℓ) h1 h2
  intro a b
  constructor
  · unfold HasDenominator₂; rw [Nat.cast_mul ( L * ℓ)]; exact (this a b).1
  · unfold HasDenominator₂; rw [Nat.cast_mul ( L * ℓ)]; exact (this a b).2
theorem dn_mat {n ℓ L : ℕ} {P Q S : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)} (hP : ∀ a b, HasDenominator₂ ℓ (P a b)) (hQ : ∀ a b, HasDenominator₂ L (Q a b))
    (hS : ∀ a b, HasDenominator₂ ℓ (S a b)) (a b) : HasDenominator₂ (ℓ * L * ℓ) ((P * Q * S) a b) := by
  rw [Matrix.mul_apply]
  refine HasDenominator₂.sum _ fun d _ => HasDenominator₂.mul ?_ (hS _ _)
  rw [Matrix.mul_apply]
  exact HasDenominator₂.sum _ fun c _ => HasDenominator₂.mul (hP _ _) (hQ _ _)
def dP (ℓ L D E : ℕ) : ℕ := ℓ * L * ℓ * D * (ℓ * L * ℓ) * E
theorem p_of {x : GL (Fin (j + 1)) (FiniteAdeles₄ K)} {a b : (FiniteAdeles₄ K)ˣ} {p : X (FiniteAdeles₄ K) j} {L ℓ D E : ℕ} (hx : HasDenominatorWithInverse ℓ x)
    (hb : HasDenominator₂ D b.val) (ha : HasDenominator₂ E (a⁻¹ : (FiniteAdeles₄ K)ˣ).val) (hq : ∀ i, HasDenominator₂ L (act x (yd a b p) i)) (i) : HasDenominator₂ (dP ℓ L D E) (p i) := by
  have hM : ∀ c d, HasDenominator₂ (ℓ * L * ℓ) (mt (yd a b p) c d) := fun c d => by
    have := dn_mat (P := x.val) (Q := mt (act x (yd a b p))) (S := (x⁻¹).val) (fun a b => (hx a b).1)
      (fun c d => hq (.inl (c, d))) (fun a b => (hx a b).2) c d
    rwa [conj_mt_act_yd] at this
  have cl_e : ∀ r, cl p r = mt (yd a b p) r.castSucc (Fin.last j) * b.val := fun r => by
    rw [mt_yd_castSucc_last, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have cD : ∀ r, HasDenominator₂ (ℓ * L * ℓ * D) (cl p r) := fun r => by rw [cl_e]; exact (hM _ _).mul hb
  have rD : ∀ c, HasDenominator₂ (ℓ * L * ℓ) (rw p c) := fun c => by rw [← mt_yd_last_castSucc a b p]; exact hM _ _
  rcases i with ⟨r, c⟩ | r | r
  · have e : mt p r c = mt (yd a b p) r.castSucc c.castSucc - cl p r * rw p c * (a⁻¹).val := by rw [mt_yd_castSucc_castSucc]; ring
    show HasDenominator₂ _ (mt p r c)
    rw [e]
    exact HasDenominator₂.sub ((hM _ _).mono ⟨D * (ℓ * L * ℓ) * E, by simp only [dP]; ring⟩) (((cD r).mul (rD c)).mul ha)
  · exact (rD r).mono ⟨D * (ℓ * L * ℓ) * E, by simp only [dP]; ring⟩
  · exact (cD r).mono ⟨ℓ * L * ℓ * E, by simp only [dP]; ring⟩
theorem lvl {x : GL (Fin (j + 1)) (FiniteAdeles₄ K)} {a b : (FiniteAdeles₄ K)ˣ} {p₀ c : X (FiniteAdeles₄ K) j} (hc : ∀ i, c i ∈ IntegralFiniteAdeles₃ K) {L₁ ℓ P B E : ℕ}
    (hx : HasDenominatorWithInverse ℓ x) (hp : ∀ i, HasDenominator₂ P (p₀ i)) (hb : HasDenominator₂ B (b⁻¹ : (FiniteAdeles₄ K)ˣ).val) (ha : HasDenominator₂ E (a⁻¹ : (FiniteAdeles₄ K)ˣ).val) :
    ∃ c' : X (FiniteAdeles₄ K) (j + 1), (∀ i, c' i ∈ IntegralFiniteAdeles₃ K) ∧ act x (yd a b (fun i => p₀ i + ((L₁ * (B * P * E * ℓ * ℓ) : ℕ) : FiniteAdeles₄ K) * c i)) =
      fun i => act x (yd a b p₀) i + (L₁ : FiniteAdeles₄ K) * c' i := by
  set Eb := B * P * E * ℓ * ℓ with hEb
  set L := L₁ * Eb with hL
  set p₁ : X (FiniteAdeles₄ K) j := fun i => p₀ i + (L : FiniteAdeles₄ K) * c i with hp₁
  have hΔ : ∀ r d, MemFractionalLattice L (B * P * E) (mt (yd a b p₁) r d - mt (yd a b p₀) r d) := fun r d => by
    induction r using Fin.lastCases with
    | last =>
      induction d using Fin.lastCases with
      | last => rw [mt_yd_last_last, mt_yd_last_last, sub_self]; exact MemFractionalLattice.zero _ _
      | cast d =>
        rw [mt_yd_last_castSucc, mt_yd_last_castSucc]
        refine MemFractionalLattice.mono (E := 1) ⟨c (.inr (.inl d)), ?_, by simpa using hc _⟩ ⟨B * P * E, by ring⟩
        show p₀ (.inr (.inl d)) + (L : FiniteAdeles₄ K) * c (.inr (.inl d)) - p₀ (.inr (.inl d)) = _
        ring
    | cast r =>
      induction d using Fin.lastCases with
      | last =>
        rw [mt_yd_castSucc_last, mt_yd_castSucc_last, ← sub_mul]
        have h1 : MemFractionalLattice (K := K) L 1 (cl p₁ r - cl p₀ r) := ⟨c (.inr (.inr r)), by
          show p₀ (.inr (.inr r)) + (L : FiniteAdeles₄ K) * c (.inr (.inr r)) - p₀ (.inr (.inr r)) = _
          ring, by simpa using hc _⟩
        exact (h1.mulR hb).mono ⟨P * E, by ring⟩
      | cast d =>
        rw [mt_yd_castSucc_castSucc, mt_yd_castSucc_castSucc]
        set cm := c (.inl (r, d))
        set cc := c (.inr (.inr r))
        set cr := c (.inr (.inl d))
        have e1 : mt p₁ r d = mt p₀ r d + (L : FiniteAdeles₄ K) * cm := rfl
        have e2 : cl p₁ r = cl p₀ r + (L : FiniteAdeles₄ K) * cc := rfl
        have e3 : rw p₁ d = rw p₀ d + (L : FiniteAdeles₄ K) * cr := rfl
        rw [e1, e2, e3]
        have d1 : HasDenominator₂ P (cc * rw p₀ d + cl p₀ r * cr + (L : FiniteAdeles₄ K) * cc * cr) := by
          refine HasDenominator₂.add (HasDenominator₂.add ?_ ?_) ?_
          · have := (dn_one (K := K) (hc (.inr (.inr r)))).mul (hp (.inr (.inl d)))
            rw [one_mul] at this; exact this
          · have := (hp (.inr (.inr r))).mul (dn_one (K := K) (hc (.inr (.inl d))))
            rw [mul_one] at this; exact this
          · exact HasDenominator₂.int (mul_mem (mul_mem (natCast_mem _ L) (hc _)) (hc _))
        have d2 : HasDenominator₂ (P * E) (cm + (cc * rw p₀ d + cl p₀ r * cr + (L : FiniteAdeles₄ K) * cc * cr) * (a⁻¹ : (FiniteAdeles₄ K)ˣ).val) :=
          HasDenominator₂.add (HasDenominator₂.int (hc _)) (d1.mul ha)
        exact MemFractionalLattice.mono (E := P * E) ⟨_, by ring, d2⟩ ⟨B, by ring⟩
  have hq : ∀ u v, MemFractionalLattice L Eb (mt (act x (yd a b p₁)) u v - mt (act x (yd a b p₀)) u v) := fun u v => by
    have e : mt (act x (yd a b p₁)) u v - mt (act x (yd a b p₀)) u v =
        ((x⁻¹).val * (mt (yd a b p₁) - mt (yd a b p₀)) * x.val) u v := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; rfl
    rw [e, Matrix.mul_apply]
    refine MemFractionalLattice.sum _ fun d _ => ?_
    rw [Matrix.mul_apply]
    refine MemFractionalLattice.mulR (E := B * P * E * ℓ) (MemFractionalLattice.sum _ fun r _ => ?_) (hx _ _).1
    exact (hΔ r d).mulL (hx _ _).2
  choose y hy hy' using hq
  refine ⟨fun i => match i with
    | .inl ab => (Eb : FiniteAdeles₄ K) * y ab.1 ab.2
    | .inr _ => 0, ?_, ?_⟩
  · rintro (ab | q)
    · exact hy' _ _
    · exact zero_mem _
  · funext i
    rcases i with ⟨u, v⟩ | r | r
    · have e : mt (act x (yd a b p₁)) u v = mt (act x (yd a b p₀)) u v + (L : FiniteAdeles₄ K) * y u v := by rw [← hy u v]; ring
      show mt (act x (yd a b p₁)) u v = mt (act x (yd a b p₀)) u v + (L₁ : FiniteAdeles₄ K) * ((Eb : FiniteAdeles₄ K) * y u v)
      rw [e, hL]; push_cast; ring
    · show rw (act x (yd a b p₁)) r = rw (act x (yd a b p₀)) r + (L₁ : FiniteAdeles₄ K) * 0
      rw [rw_q, rw_q]; simp
    · show cl (act x (yd a b p₁)) r = cl (act x (yd a b p₀)) r + (L₁ : FiniteAdeles₄ K) * 0
      rw [cl_q, cl_q]; simp
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
section nr
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] {n : ℕ}
theorem act_add (x : GL (Fin n) R) (p q : X R n) : act x (p + q) = act x p + act x q := by
  funext i
  rcases i with ⟨a, b⟩ | a | a
  · show ((x⁻¹).val * mt (p + q) * x.val) a b = ((x⁻¹).val * mt p * x.val) a b + ((x⁻¹).val * mt q * x.val) a b
    have : mt (p + q) = mt p + mt q := Matrix.ext fun _ _ => rfl
    rw [this, Matrix.mul_add, Matrix.add_mul]; rfl
  · show (rw (p + q) ᵥ* x.val) a = (rw p ᵥ* x.val) a + (rw q ᵥ* x.val) a
    have : rw (p + q) = rw p + rw q := rfl
    rw [this, add_vecMul]; rfl
  · show ((x⁻¹).val *ᵥ cl (p + q)) a = ((x⁻¹).val *ᵥ cl p) a + ((x⁻¹).val *ᵥ cl q) a
    have : cl (p + q) = cl p + cl q := rfl
    rw [this, mulVec_add]; rfl
theorem act_smul (x : GL (Fin n) R) (r : ℝ) (p : X R n) : act x (r • p) = r • act x p := by
  funext i
  rcases i with ⟨a, b⟩ | a | a
  · show ((x⁻¹).val * mt (r • p) * x.val) a b = r • ((x⁻¹).val * mt p * x.val) a b
    have : mt (r • p) = r • mt p := Matrix.ext fun _ _ => rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]; rfl
  · show (rw (r • p) ᵥ* x.val) a = r • (rw p ᵥ* x.val) a
    have : rw (r • p) = r • rw p := rfl
    rw [this, smul_vecMul]; rfl
  · show ((x⁻¹).val *ᵥ cl (r • p)) a = r • ((x⁻¹).val *ᵥ cl p) a
    have : cl (r • p) = r • cl p := rfl
    rw [this, mulVec_smul]; rfl
theorem act_le {x : GL (Fin n) R} {B : ℝ} (hn : 0 < n) (hB : 1 ≤ B) (h1 : ∀ c d, ‖x.val c d‖ ≤ B) (h2 : ∀ c d, ‖(x⁻¹).val c d‖ ≤ B)
    (z : X R n) : ‖act x z‖ ≤ (n : ℝ) ^ 2 * B ^ 2 * ‖z‖ := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have z0 := norm_nonneg z
  have comp : ∀ i, ‖z i‖ ≤ ‖z‖ := fun i => norm_le_pi_norm z i
  have c1 : (n : ℝ) * (‖z‖ * B) ≤ (n : ℝ) ^ 2 * B ^ 2 * ‖z‖ := by
    have : (n : ℝ) * B ≤ (n : ℝ) ^ 2 * B ^ 2 := by nlinarith [mul_pos (by linarith : (0 : ℝ) < n) (by linarith : (0 : ℝ) < B), one_le_mul_of_one_le_of_one_le n1 hB]
    nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact mat3 (by linarith) z0 (P := (x⁻¹).val) (Q := mt z) (S := x.val) h2 (fun c d => comp (.inl (c, d))) h1 a b
  · show ‖(rw z ᵥ* x.val) a‖ ≤ _
    simp only [vecMul, dotProduct]
    refine (norm_sum_le _ _).trans (((Finset.sum_le_card_nsmul _ _ (‖z‖ * B) fun d _ =>
      (norm_mul_le _ _).trans (mul_le_mul (comp _) (h1 _ _) (norm_nonneg _) z0))).trans ?_)
    simpa using c1
  · show ‖((x⁻¹).val *ᵥ cl z) a‖ ≤ _
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (((Finset.sum_le_card_nsmul _ _ (‖z‖ * B) fun d _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (h2 _ _) (comp _) (norm_nonneg _) (by linarith)).trans (by rw [mul_comm])))).trans ?_)
    simpa using c1
variable [FiniteDimensional ℝ R]
def aL (x : GL (Fin n) R) : X R n →L[ℝ] X R n :=
  LinearMap.toContinuousLinearMap { toFun := act x, map_add' := act_add x, map_smul' := act_smul x }
theorem aL_apply_eq_act (x : GL (Fin n) R) (z : X R n) : aL x z = act x z := rfl
theorem norm_aL_le_sq_mul_sq {x : GL (Fin n) R} {B : ℝ} (hn : 0 < n) (hB : 1 ≤ B) (h1 : ∀ c d, ‖x.val c d‖ ≤ B) (h2 : ∀ c d, ‖(x⁻¹).val c d‖ ≤ B) :
    ‖aL x‖ ≤ (n : ℝ) ^ 2 * B ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => act_le hn hB h1 h2 z
theorem yd_hasTemperateGrowth (A B : Rˣ) : (fun a : X R j => yd A B a).HasTemperateGrowth := by
  have pr : ∀ i, (fun a : X R j => a i).HasTemperateGrowth := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MatrixRowColumnIndex j => R) i).hasTemperateGrowth
  have comp : ∀ i, (fun a : X R j => yd A B a i).HasTemperateGrowth := fun i => by
    rcases i with ⟨r, s⟩ | r | r
    · show (fun a : X R j => mt (yd A B a) r s).HasTemperateGrowth
      induction r using Fin.lastCases with
      | last =>
        induction s using Fin.lastCases with
        | last => simp only [mt_yd_last_last]; exact .const _
        | cast s => simp only [mt_yd_last_castSucc]; exact pr _
      | cast r =>
        induction s using Fin.lastCases with
        | last => simp only [mt_yd_castSucc_last]; exact (pr _).mul (.const _)
        | cast s => simp only [mt_yd_castSucc_castSucc]; exact (pr _).add (((pr _).mul (pr _)).mul (.const _))
    · exact .const _
    · exact .const _
  have e : (fun a : X R j => yd A B a) = fun a => ∑ i, ContinuousLinearMap.single ℝ (fun _ : MatrixRowColumnIndex (j + 1) => R) i (yd A B a i) := funext fun a => by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Function.HasTemperateGrowth.sum fun i _ => (ContinuousLinearMap.hasTemperateGrowth _).comp (comp i)
end nr
theorem e1a {C' n C₁ hs Y p : ℝ} (hC' : 0 ≤ C') (hn : 0 ≤ n) (hC₁ : 0 ≤ C₁) (Y1 : 1 ≤ Y) (hs0 : 0 ≤ hs) (h1 : hs ≤ C₁ * Y ^ 2)
    (t : 1 + p ≤ 1 + C' * (n ^ 2 * hs ^ 2 * Y) ^ 2) : 1 + p ≤ (1 + C' * (n ^ 2 * C₁ ^ 2) ^ 2) * Y ^ 10 := by
  have a1 : n ^ 2 * hs ^ 2 * Y ≤ n ^ 2 * C₁ ^ 2 * Y ^ 5 := by
    have : hs ^ 2 ≤ (C₁ * Y ^ 2) ^ 2 := pow_le_pow_left₀ hs0 h1 2
    calc n ^ 2 * hs ^ 2 * Y ≤ n ^ 2 * (C₁ * Y ^ 2) ^ 2 * Y := by gcongr
      _ = _ := by ring
  have a2 : (n ^ 2 * hs ^ 2 * Y) ^ 2 ≤ (n ^ 2 * C₁ ^ 2 * Y ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
  have Y10 : 1 ≤ Y ^ 10 := one_le_pow₀ Y1
  have e : (n ^ 2 * C₁ ^ 2 * Y ^ 5) ^ 2 = (n ^ 2 * C₁ ^ 2) ^ 2 * Y ^ 10 := by ring
  rw [e] at a2
  have b1 : C' * (n ^ 2 * hs ^ 2 * Y) ^ 2 ≤ C' * ((n ^ 2 * C₁ ^ 2) ^ 2 * Y ^ 10) := mul_le_mul_of_nonneg_left a2 hC'
  calc 1 + p ≤ Y ^ 10 + C' * ((n ^ 2 * C₁ ^ 2) ^ 2 * Y ^ 10) := by linarith
    _ = _ := by ring
theorem e1b (C₁ C₂ Y : ℝ) (R N : ℕ) : (C₁ * Y ^ 2) ^ R * (C₂ * Y ^ 10) ^ N = C₁ ^ R * C₂ ^ N * Y ^ (2 * R + 10 * N) := by
  rw [mul_pow, mul_pow, pow_add, ← pow_mul, ← pow_mul]; ring
theorem E1 (a b : (AdeleRingProduct K)ˣ) (R N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ AdelicCutoffSet K j, ∀ p : X (AdeleRingProduct K) j,
    hS s ^ R * (1 + ‖RankinSelbergTheory.inf p‖) ^ N ≤ C * (1 + ‖RankinSelbergTheory.inf (act (jG s) (yd a b p))‖) ^ (2 * R + 10 * N) := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = 1 + ‖((b⁻¹ : (AdeleRingProduct K)ˣ).val).1‖ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 1 + 2 * (((j : ℝ) + 1) ^ 4 * 2 ^ 4) := ⟨_, rfl⟩
  have Cb1 : 0 ≤ Cb := by rw [hCb]; positivity
  have C01 : 0 ≤ C₀ := by rw [hC₀]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = C₀ * Cb ^ 2 := ⟨_, rfl⟩
  have C₁1 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨C', hC'⟩ : ∃ C', C' = (1 + ‖(uI b).val‖) * (1 + ‖((uI a)⁻¹).val‖) := ⟨_, rfl⟩
  have C'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; positivity
  refine ⟨C₁ ^ R * (1 + C' * (n ^ 2 * C₁ ^ 2) ^ 2) ^ N, by positivity, fun s hs p => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 + ‖RankinSelbergTheory.inf (act (jG s) (yd a b p))‖ := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by rw [hY]; linarith [norm_nonneg (RankinSelbergTheory.inf (act (jG s) (yd a b p)))]
  have h1 : hS s ≤ C₁ * Y ^ 2 := by
    have := hS_q hs a b p
    rw [← hY, ← hCb, ← hC₀] at this
    have e : C₀ * (Cb * Y) ^ 2 = C₁ * Y ^ 2 := by rw [hC₁, mul_pow]; ring
    rw [e] at this
    exact this
  have h2 := e1a (p := ‖RankinSelbergTheory.inf p‖) C'0 n0 C₁1 Y1 (zero_le_one.trans (hS_one s)) h1 (by
    have t := p_q (s := s) a b p
    rw [← hY, ← hC', ← hn] at t
    exact t)
  rw [← hY, ← e1b]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (hS_one s)) h1 R)
    (pow_le_pow_left₀ (by linarith [norm_nonneg (RankinSelbergTheory.inf p)]) h2 N) (by positivity) (by positivity)
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em Lev wt)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem act_join_eq_join (s : G K (j + 1)) (a b : (AdeleRingProduct K)ˣ) (a₁ : X (ArchimedeanCompletionProduct K) j) (b₀ : X (FiniteAdeles₄ K) j) :
    act (jG s) (yd a b (jn a₁ b₀)) = jn (aL (xI s) (yd (uI a) (uI b) a₁)) (act s.2 (yd (uF a) (uF b) b₀)) := by
  funext i
  exact Prod.ext (congrFun (inf_q s a b (jn a₁ b₀)) i) (congrFun (fin_q s a b (jn a₁ b₀)) i)
theorem den_data (a b : (AdeleRingProduct K)ˣ) {L : ℕ} (hL : 0 < L) : ∃ ℓ P B E : ℕ, 0 < ℓ ∧ 0 < P ∧ 0 < B ∧ 0 < E ∧ HasDenominator₂ B (uF b)⁻¹.val ∧ HasDenominator₂ E (uF a)⁻¹.val ∧
    ∀ s ∈ AdelicCutoffSet K j, ∀ p : X (AdeleRingProduct K) j, Lev L (act (jG s) (yd a b p)) → HasDenominatorWithInverse ℓ s.2 ∧ Lev P p := by
  obtain ⟨B, B0, hB⟩ := den (uF b)⁻¹.val
  obtain ⟨D, D0, hD⟩ := den (uF b).val
  obtain ⟨E, E0, hE⟩ := den (uF a)⁻¹.val
  have l0 : 0 < (L * B) * (L * B) := by positivity
  refine ⟨(L * B) * (L * B), dP ((L * B) * (L * B)) L D E, B, E, l0, by unfold dP; positivity, B0, E0, hB, hE, fun s hs p hq => ?_⟩
  have hq' : ∀ i, HasDenominator₂ L (act s.2 (yd (uF a) (uF b) (RankinSelbergTheory.fin p)) i) := fun i => by
    have := hq i
    rw [show (act (jG s) (yd a b p) i).2 = act s.2 (yd (uF a) (uF b) (RankinSelbergTheory.fin p)) i from congrFun (fin_q s a b p) i] at this
    exact this
  have c := bounded_denominator_of_act hs.2.2 hL B0 hB hq'
  exact ⟨c, fun i => p_of c hD hE hq' i⟩
def cT (R ℓ : ℕ) (s : G K (j + 1)) : ℝ := if HasDenominatorWithInverse ℓ s.2 then hS s ^ (-(R : ℝ)) else 0
theorem cT_nonneg₂ (R ℓ : ℕ) (s : G K (j + 1)) : 0 ≤ cT R ℓ s := by
  unfold cT; split_ifs
  · exact Real.rpow_nonneg (zero_le_one.trans (hS_one s)) _
  · exact le_rfl
theorem est {Y H A C₁ M Q : ℝ} {i e N R N' : ℕ} (Y1 : 1 ≤ Y) (H1 : 1 ≤ H) (A1 : 1 ≤ A)
    (hE : H ^ (2 * i + R) * A ^ (e * i + N) ≤ C₁ * Y ^ N') (M0 : 0 ≤ M) (Q0 : 0 ≤ Q) :
    M * Y ^ (-(N' : ℝ)) * (Q * H ^ (2 * i) * A ^ (e * i)) ≤ (M * Q * C₁) * H ^ (-(R : ℝ)) * A ^ (-(N : ℝ)) := by
  have y0 : 0 < Y := by linarith
  have h0 : 0 < H := by linarith
  have a0 : 0 < A := by linarith
  rw [Real.rpow_neg y0.le, Real.rpow_neg h0.le, Real.rpow_neg a0.le, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  have yp : 0 < Y ^ N' := by positivity
  have hp : 0 < H ^ R := by positivity
  have ap : 0 < A ^ N := by positivity
  rw [pow_add, pow_add] at hE
  have : H ^ (2 * i) * A ^ (e * i) * (H ^ R * A ^ N) ≤ C₁ * Y ^ N' := by nlinarith
  have e1 : M * (Y ^ N')⁻¹ * (Q * H ^ (2 * i) * A ^ (e * i)) = (M * Q) * (H ^ (2 * i) * A ^ (e * i) * (H ^ R * A ^ N)) * ((Y ^ N')⁻¹ * (H ^ R)⁻¹ * (A ^ N)⁻¹) := by
    field_simp
  have e2 : M * Q * C₁ * (H ^ R)⁻¹ * (A ^ N)⁻¹ = (M * Q) * (C₁ * Y ^ N') * ((Y ^ N')⁻¹ * (H ^ R)⁻¹ * (A ^ N)⁻¹) := by
    field_simp
  rw [e1, e2]
  gcongr
theorem maj {T : Type} [MeasurableSpace T] {ρ : Measure T} {σ : T → G K (j + 1)} {R : ℕ} (hsu : ∀ᵐ t ∂ρ, σ t ∈ AdelicCutoffSet K j)
    (hig : ∀ ℓ, 0 < ℓ → Integrable (fun t => cT R ℓ (σ t)) ρ) (a b : (AdeleRingProduct K)ˣ) (Φ : X (AdeleRingProduct K) (j + 1) → ℂ) {L : ℕ} (hL : 0 < L)
    (hb : ∀ N : ℕ, ∃ M : ℝ, ∀ q, ‖Φ q‖ ≤ M * wt L N q) :
    ∃ L', 0 < L' ∧ ∀ N : ℕ, ∃ M : ℝ, ∀ p : X (AdeleRingProduct K) j, ∫⁻ t, ‖Φ (act (jG (σ t)) (yd a b p))‖ₑ ∂ρ ≤ ENNReal.ofReal (M * wt L' N p) := by
  obtain ⟨ℓ, P, B, E, l0, P0, B0, E0, hB, hE, hd⟩ := den_data (j := j) a b hL
  refine ⟨P, P0, fun N => ?_⟩
  obtain ⟨C, C0, hC⟩ := E1 (j := j) a b R N
  obtain ⟨M₀, hM₀⟩ := hb (2 * R + 10 * N)
  set I := ∫ t, cT R ℓ (σ t) ∂ρ
  have I0 : 0 ≤ I := integral_nonneg fun t => cT_nonneg₂ _ _ _
  refine ⟨|M₀| * C * I, fun p => ?_⟩
  have wn : 0 ≤ wt P N p := by unfold wt; split_ifs <;> positivity
  have pw : ∀ t, σ t ∈ AdelicCutoffSet K j → ‖Φ (act (jG (σ t)) (yd a b p))‖ ≤ (|M₀| * C * wt P N p) * cT R ℓ (σ t) := fun t hs => by
    by_cases hq : Lev L (act (jG (σ t)) (yd a b p))
    · obtain ⟨c1, c2⟩ := hd _ hs p hq
      have := hM₀ (act (jG (σ t)) (yd a b p))
      unfold wt at this
      rw [if_pos hq] at this
      unfold wt cT
      rw [if_pos c2, if_pos c1]
      have e := est (i := 0) (e := 0) (N := N) (R := R) (N' := 2 * R + 10 * N) (Q := 1) (M := |M₀|)
        (Y := 1 + ‖RankinSelbergTheory.inf (act (jG (σ t)) (yd a b p))‖) (H := hS (σ t)) (A := 1 + ‖RankinSelbergTheory.inf p‖) (C₁ := C)
        (by linarith [norm_nonneg (RankinSelbergTheory.inf (act (jG (σ t)) (yd a b p)))]) (hS_one _) (by linarith [norm_nonneg (RankinSelbergTheory.inf p)])
        (by simpa using hC _ hs p) (abs_nonneg _) zero_le_one
      simp only [mul_zero, pow_zero, mul_one, zero_mul, zero_add] at e
      push_cast at this e
      calc _ ≤ _ := this
        _ ≤ |M₀| * (1 + ‖RankinSelbergTheory.inf (act (jG (σ t)) (yd a b p))‖) ^ (-(2 * (R : ℝ) + 10 * N)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := e.trans (le_of_eq (by ring))
    · have : Φ (act (jG (σ t)) (yd a b p)) = 0 := by
        have := hM₀ (act (jG (σ t)) (yd a b p))
        unfold wt at this
        rw [if_neg hq, mul_zero] at this
        exact norm_le_zero_iff.1 this
      rw [this, norm_zero]
      exact mul_nonneg (by positivity) (cT_nonneg₂ _ _ _)
  calc ∫⁻ t, ‖Φ (act (jG (σ t)) (yd a b p))‖ₑ ∂ρ
      ≤ ∫⁻ t, ENNReal.ofReal ((|M₀| * C * wt P N p) * cT R ℓ (σ t)) ∂ρ := lintegral_mono_ae (hsu.mono fun t ht => by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (pw t ht))
    _ = ENNReal.ofReal (∫ t, (|M₀| * C * wt P N p) * cT R ℓ (σ t) ∂ρ) :=
        (ofReal_integral_eq_lintegral_ofReal ((hig ℓ l0).const_mul _)
          (Eventually.of_forall fun t => mul_nonneg (by positivity) (cT_nonneg₂ _ _ _))).symm
    _ = _ := by rw [integral_const_mul]; congr 1; ring
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em Lev wt)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem sq_mul_sq_mul_mul_pow_pow (n H c A : ℝ) (e i : ℕ) : (n ^ 2 * H ^ 2 * c * A ^ e) ^ i = (n ^ 2 * c) ^ i * H ^ (2 * i) * A ^ (e * i) := by
  rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
section g
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
theorem contDiff_linearAction_comp (x : GL (Fin (j + 1)) R) (A B : Rˣ) : ContDiff ℝ ∞ fun a₁ : X R j => aL x (yd A B a₁) :=
  (aL x).contDiff.comp (yd_hasTemperateGrowth A B).1
end g
set_option maxHeartbeats 4000000 in
theorem yd_hasTemperateGrowth_archimedean (A B : (ArchimedeanCompletionProduct K)ˣ) : (fun a₁ : X (ArchimedeanCompletionProduct K) j => yd A B a₁).HasTemperateGrowth := yd_hasTemperateGrowth A B
set_option maxHeartbeats 4000000 in
theorem cdY (x : GL (Fin (j + 1)) (ArchimedeanCompletionProduct K)) (A B : (ArchimedeanCompletionProduct K)ˣ) : ContDiff ℝ ∞ fun a₁ : X (ArchimedeanCompletionProduct K) j => aL x (yd A B a₁) := contDiff_linearAction_comp x A B
set_option maxHeartbeats 4000000 in
theorem norm_linearAction_le {n : ℕ} (s : G K (n + 1)) : ‖aL (xI s)‖ ≤ ((n + 1 + 0 : ℕ) : ℝ) ^ 2 * hS s ^ 2 :=
  norm_aL_le_sq_mul_sq (x := xI s) (Nat.succ_pos n) (hS_one s) (xI_le s) (xIi_le s)
theorem comp_bd {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : W → ℂ} {y : V → W}
    {L : W →L[ℝ] W} {i e : ℕ} {Cc Cy Lb A : ℝ} {a₀ : V} (hg : ContDiff ℝ ∞ g) (hy : ContDiff ℝ ∞ y) (hL : ‖L‖ ≤ Lb) (Lb1 : 1 ≤ Lb) (A1 : 1 ≤ A)
    (Cy0 : 0 ≤ Cy) (hA : A = 1 + ‖a₀‖) (hyb : ∀ k ≤ i, ‖iteratedFDeriv ℝ k y a₀‖ ≤ Cy * (1 + ‖a₀‖) ^ e)
    (hC : ∀ k ≤ i, ‖iteratedFDeriv ℝ k g (L (y a₀))‖ ≤ Cc) :
    ‖iteratedFDeriv ℝ i (g ∘ (L ∘ y)) a₀‖ ≤ i.factorial * Cc * (Lb * (1 + Cy) * A ^ e) ^ i := by
  have D1 : 1 ≤ Lb * (1 + Cy) * A ^ e := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le Lb1 (by linarith)) (one_le_pow₀ A1)
  refine norm_iteratedFDeriv_comp_le (n := i) hg (L.contDiff.comp hy) (WithTop.coe_le_coe.2 le_top) a₀ hC fun k k1 hk => ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hy.contDiffAt (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have t1 := hyb k hk
  rw [← hA] at t1
  calc ‖L‖ * ‖iteratedFDeriv ℝ k y a₀‖ ≤ Lb * (Cy * A ^ e) := mul_le_mul hL t1 (norm_nonneg _) (by linarith)
    _ ≤ Lb * (1 + Cy) * A ^ e := by
        have : 0 ≤ Lb * A ^ e := by have : 0 < A := by linarith
                                    positivity
        nlinarith
    _ ≤ _ := le_self_pow₀ D1 (by omega)
theorem cdF (s : G K (j + 1)) (a b : (AdeleRingProduct K)ˣ) {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} (hΦ : ∀ b, ContDiff ℝ ∞ fun a => Φ (jn a b)) (b₀ : X (FiniteAdeles₄ K) j) :
    ContDiff ℝ ∞ fun a₁ : X (ArchimedeanCompletionProduct K) j => Φ (act (jG s) (yd a b (jn a₁ b₀))) := by
  have e : (fun a₁ : X (ArchimedeanCompletionProduct K) j => Φ (act (jG s) (yd a b (jn a₁ b₀)))) =
      (fun z => Φ (jn z (act s.2 (yd (uF a) (uF b) b₀)))) ∘ fun a₁ => aL (xI s) (yd (uI a) (uI b) a₁) :=
    funext fun a₁ => by show Φ _ = Φ _; rw [act_join_eq_join]
  rw [e]
  exact (hΦ _).comp (cdY (xI s) (uI a) (uI b))
set_option maxHeartbeats 8000000 in
theorem dB {R : ℕ} (a b : (AdeleRingProduct K)ˣ) {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} {L : ℕ} (hS' : ∀ m N : ℕ, ∃ M : ℝ, IsSchwartzBruhatWithBounds L m N M Φ) (ℓ : ℕ)
    (hd : ∀ s ∈ AdelicCutoffSet K j, ∀ p : X (AdeleRingProduct K) j, Lev L (act (jG s) (yd a b p)) → HasDenominatorWithInverse ℓ s.2) (i N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ AdelicCutoffSet K j, ∀ (b₀ : X (FiniteAdeles₄ K) j) (a₀ : X (ArchimedeanCompletionProduct K) j),
      ‖iteratedFDeriv ℝ i (fun a₁ : X (ArchimedeanCompletionProduct K) j => Φ (act (jG s) (yd a b (jn a₁ b₀)))) a₀‖ ≤ C * cT R ℓ s * (1 + ‖a₀‖) ^ (-(N : ℝ)) := by
  have yT := yd_hasTemperateGrowth_archimedean (j := j) (uI a) (uI b)
  obtain ⟨e, Cy, Cy0, hy⟩ := yT.norm_iteratedFDeriv_le_uniform i
  obtain ⟨C₁, C₁0, hC₁⟩ := E1 (j := j) a b (2 * i + R) (e * i + N)
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, N' = 2 * (2 * i + R) + 10 * (e * i + N) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := hS' i N'
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((j + 1 + 0 : ℕ) : ℝ) := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (i.factorial : ℝ) * (n ^ 2 * (1 + Cy)) ^ i := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨|M| * Q * C₁, by positivity, fun s hs b₀ a₀ => ?_⟩
  by_cases hc : HasDenominatorWithInverse ℓ s.2
  · have gc : ContDiff ℝ ∞ fun z => Φ (jn z (act s.2 (yd (uF a) (uF b) b₀))) := hM.2.2.1 _
    have Lb := norm_linearAction_le (n := j) s
    rw [← hn] at Lb
    have e0 : (fun a₁ : X (ArchimedeanCompletionProduct K) j => Φ (act (jG s) (yd a b (jn a₁ b₀)))) =
        (fun z => Φ (jn z (act s.2 (yd (uF a) (uF b) b₀)))) ∘ (aL (xI s) ∘ fun a₁ => yd (uI a) (uI b) a₁) :=
      funext fun a₁ => by show Φ _ = Φ _; rw [act_join_eq_join]; rfl
    obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 + ‖aL (xI s) (yd (uI a) (uI b) a₀)‖ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = 1 + ‖a₀‖ := ⟨_, rfl⟩
    have Y1 : 1 ≤ Y := by rw [hY]; linarith [norm_nonneg (aL (xI s) (yd (uI a) (uI b) a₀))]
    have A1 : 1 ≤ A := by rw [hA]; linarith [norm_nonneg a₀]
    have H1 := hS_one s
    have Lb1 : 1 ≤ n ^ 2 * hS s ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) (one_le_pow₀ H1)
    have key := comp_bd (i := i) (Cc := |M| * Y ^ (-(N' : ℝ))) gc yT.1 Lb Lb1 A1 Cy0 hA (fun k hk => hy k hk a₀) (fun k hk => by
        have := hM.2.2.2 k hk (aL (xI s) (yd (uI a) (uI b) a₀)) (act s.2 (yd (uF a) (uF b) b₀))
        rw [← hY] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.rpow_nonneg (by linarith) _)))
    have eE := est (i := i) (e := e) (N := N) (R := R) (N' := N') (Q := Q) (M := |M|) (Y := Y) (H := hS s) (A := A) (C₁ := C₁)
      Y1 H1 A1 (by
        have := hC₁ s hs (jn a₀ b₀)
        rw [act_join_eq_join, ← hN'] at this
        rw [hY, hA]
        exact this) (abs_nonneg _) Q0
    rw [e0]
    unfold cT; rw [if_pos hc, ← hA]
    refine key.trans (le_trans (le_of_eq ?_) eE)
    rw [sq_mul_sq_mul_mul_pow_pow, hQ]; ring
  · have z : (fun a₁ : X (ArchimedeanCompletionProduct K) j => Φ (act (jG s) (yd a b (jn a₁ b₀)))) = fun _ => 0 :=
      funext fun a₁ => by_contra fun h => hc (hd s hs _ ((hM).1 _ h))
    rw [z, iteratedFDeriv_zero_fun]
    unfold cT; rw [if_neg hc]; simp
theorem act_cont {n : ℕ} (y : X (AdeleRingProduct K) n) : Continuous fun x : GL (Fin n) (AdeleRingProduct K) => act x y := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact ((Units.continuous_coe_inv.matrix_mul continuous_const).matrix_mul Units.continuous_val).matrix_elem a b
  · exact (continuous_apply a).comp (continuous_const.matrix_vecMul Units.continuous_val)
  · exact (continuous_apply a).comp (Units.continuous_coe_inv.matrix_mulVec continuous_const)
theorem norm_iteratedFDeriv_mul_const_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℂ} (hh : ContDiff ℝ ∞ h) {z : ℂ} (hz : ‖z‖ ≤ 1) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun a => h a * z) x‖ ≤ ‖iteratedFDeriv ℝ i h x‖ := by
  have e : (fun a => h a * z) = z • h := funext fun a => by simp [mul_comm]
  rw [e, iteratedFDeriv_const_smul_apply (hh.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open RankinSelbergTheory (G em Lev wt)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
set_option maxHeartbeats 8000000 in
theorem schwartz_descent_integral {T : Type} [MeasurableSpace T] {ρ : Measure T} {σ : T → G K (j + 1)} {R : ℕ} (hms : Measurable σ) (hsu : ∀ᵐ t ∂ρ, σ t ∈ AdelicCutoffSet K j)
    (hig : ∀ ℓ, 0 < ℓ → Integrable (fun t => cT R ℓ (σ t)) ρ) (a b : (AdeleRingProduct K)ˣ) (Φ : X (AdeleRingProduct K) (j + 1) → ℂ) {L : ℕ} (hL : 0 < L)
    (hSB : ∀ m N : ℕ, ∃ M : ℝ, IsSchwartzBruhatWithBounds L m N M Φ) (hc : Continuous Φ) (m : T → ℂ) (hmm : Measurable m) (hm1 : ∀ t, ‖m t‖ ≤ 1) :
    IsAdelicSchwartzBruhat fun p : X (AdeleRingProduct K) j => ∫ t, Φ (act (jG (σ t)) (yd a b p)) * m t ∂ρ := by
  obtain ⟨ℓ, P, B, E, l0, P0, B0, E0, hB, hE, hd⟩ := den_data (j := j) a b hL
  obtain ⟨M0, hM0⟩ := hSB 0 0
  have supp : ∀ q, Φ q ≠ 0 → Lev L q := hM0.1
  obtain ⟨L₅, hL₅⟩ : ∃ L₅, L₅ = L * (B * P * E * ℓ * ℓ) := ⟨_, rfl⟩
  have PL : P ∣ L₅ := ⟨L * B * E * ℓ * ℓ, by rw [hL₅]; ring⟩
  have L0 : 0 < L₅ := by rw [hL₅]; positivity
  have hd' : ∀ s ∈ AdelicCutoffSet K j, ∀ p : X (AdeleRingProduct K) j, Lev L (act (jG s) (yd a b p)) → HasDenominatorWithInverse ℓ s.2 := fun s hs p h => (hd s hs p h).1
  choose C C0 hC using fun i N => dB (R := R) a b hSB ℓ hd' i N
  have cd : ∀ b₀ t, ContDiff ℝ ∞ fun a₁ : X (ArchimedeanCompletionProduct K) j => Φ (act (jG (σ t)) (yd a b (jn a₁ b₀))) * m t := fun b₀ t =>
    (cdF (σ t) a b hM0.2.2.1 b₀).mul contDiff_const
  have mf : ∀ (b₀ : X (FiniteAdeles₄ K) j) (a₁ : X (ArchimedeanCompletionProduct K) j), Measurable fun t => Φ (act (jG (σ t)) (yd a b (jn a₁ b₀))) * m t := fun b₀ a₁ =>
    ((hc.comp ((act_cont _).comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous)).measurable.comp hms).mul hmm
  have main := fun b₀ => contDiff_integral_and_iteratedFDeriv (ρ := ρ) (fun t (a₁ : X (ArchimedeanCompletionProduct K) j) => Φ (act (jG (σ t)) (yd a b (jn a₁ b₀))) * m t) (cd b₀) (mf b₀)
    (fun i t => C i 0 * cT R ℓ (σ t)) (fun i => (hig ℓ l0).const_mul _) (fun i => hsu.mono fun t ht a₁ => by
      refine (norm_iteratedFDeriv_mul_const_le (cdF (σ t) a b hM0.2.2.1 b₀) (hm1 t) i a₁).trans ((hC i 0 _ ht b₀ a₁).trans (le_of_eq ?_))
      simp)
  refine ⟨L₅, L0, fun p hp => ?_, fun a₁ b₀ c hc' => ?_, fun b₀ => (main b₀).1, fun m' N => ?_⟩
  · by_contra hn
    apply hp
    have hnP : ¬ Lev P p := fun h => hn fun i => HasDenominator₂.mono (h i) PL
    refine integral_eq_zero_of_ae (hsu.mono fun t ht => ?_)
    have : Φ (act (jG (σ t)) (yd a b p)) = 0 := by_contra fun h => hnP (hd _ ht p (supp _ h)).2
    simp [this]
  · refine integral_congr_ae (hsu.mono fun t ht => ?_)
    show Φ _ * m t = Φ _ * m t
    congr 1
    have Z : ∀ p : X (AdeleRingProduct K) j, ¬ (HasDenominatorWithInverse ℓ (σ t).2 ∧ Lev P p) → Φ (act (jG (σ t)) (yd a b p)) = 0 := fun p h =>
      by_contra fun h' => h (hd _ ht p (supp _ h'))
    by_cases h1 : HasDenominatorWithInverse ℓ (σ t).2
    · by_cases h2 : ∀ i, HasDenominator₂ P (b₀ i)
      · obtain ⟨c', hc'', e⟩ := lvl (x := (σ t).2) (a := uF a) (b := uF b) (p₀ := b₀) (c := c) (L₁ := L) hc' h1 h2 hB hE
        rw [act_join_eq_join, act_join_eq_join, hL₅, e]
        exact hM0.2.1 _ _ c' hc''
      · have l1 : ¬ Lev P (jn a₁ b₀) := fun h => h2 h
        have l2 : ¬ Lev P (jn a₁ fun i => b₀ i + (L₅ : FiniteAdeles₄ K) * c i) := fun h => h2 fun i => by
          have h3 : HasDenominator₂ P (b₀ i + (L₅ : FiniteAdeles₄ K) * c i) := h i
          have h4 : HasDenominator₂ P ((L₅ : FiniteAdeles₄ K) * c i) := HasDenominator₂.int (mul_mem (natCast_mem _ _) (hc' i))
          simpa using h3.sub h4
        rw [Z _ (fun h => l2 h.2), Z _ (fun h => l1 h.2)]
    · rw [Z _ (fun h => h1 h.1), Z _ (fun h => h1 h.1)]
  · refine ⟨C m' N * ∫ t, cT R ℓ (σ t) ∂ρ, fun a₁ b₀ => ?_⟩
    have e := (main b₀).2 m' a₁
    refine (congrArg norm e).le.trans ?_
    refine (norm_integral_le_of_norm_le (g := fun t => C m' N * cT R ℓ (σ t) * (1 + ‖a₁‖) ^ (-(N : ℝ)))
      (((hig ℓ l0).const_mul _).mul_const _) (hsu.mono fun t ht => ?_)).trans (le_of_eq ?_)
    · exact (norm_iteratedFDeriv_mul_const_le (cdF (σ t) a b hM0.2.2.1 b₀) (hm1 t) m' a₁).trans (hC m' N _ ht b₀ a₁)
    · rw [integral_mul_const, integral_const_mul]
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G em Lev wt)
open SimpleTraceFormula (cp FiniteAdelicGLAwayFrom₂ LG)
section gen
instance lg_prod₂ {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B] :
    LG (A × B) := { toBorelSpace := Prod.borelSpace }
instance lgPi {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, LG (A i)] :
    LG (∀ i, A i) := { toBorelSpace := Pi.borelSpace }
theorem prod_haar {A B : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B]
    (m : Measure A) [m.IsHaarMeasure] (m' : Measure B) [m'.IsHaarMeasure] : (m.prod m').IsHaarMeasure := by
  have := sfinite_of_isHaarMeasure m; have := sfinite_of_isHaarMeasure m'; infer_instance
theorem pi_haar {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, LG (A i)]
    (m : ∀ i, Measure (A i)) [∀ i, (m i).IsHaarMeasure] : (Measure.pi m).IsHaarMeasure := by
  have := fun i => sigmaFinite_of_isHaarMeasure (m i); infer_instance
theorem int_prod {H A B : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
    [Group B] [TopologicalSpace B] [MeasurableSpace B] [LG B] (e : H ≃ₜ* A × B) (μ : Measure H) [μ.IsHaarMeasure]
    (m : Measure A) [m.IsHaarMeasure] (m' : Measure B) [m'.IsHaarMeasure] {f : A → ℝ} (hf : Integrable f m) {C : Set B} (hC : IsCompact C) :
    Integrable (fun x => f (e x).1 * C.indicator (fun _ => (1 : ℝ)) (e x).2) μ := by
  have := prod_haar m m'
  have h0 : ((m.prod m').map e.symm).IsHaarMeasure := e.symm.isHaarMeasure_map _
  have e1 := Measure.isMulLeftInvariant_eq_smul μ ((m.prod m').map e.symm)
  have g : Integrable (fun z : A × B => f z.1 * C.indicator (fun _ => (1 : ℝ)) z.2) (m.prod m') :=
    hf.mul_prod (((integrableOn_const hC.measure_lt_top.ne).integrable_indicator hC.measurableSet))
  have g2 : Integrable (fun x => f (e x).1 * C.indicator (fun _ => (1 : ℝ)) (e x).2) ((m.prod m').map e.symm) := by
    have mb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
    rw [mb.integrable_map_iff]
    refine g.congr (Eventually.of_forall fun z => ?_)
    simp
  rw [e1]
  exact g2.smul_measure ENNReal.coe_ne_top
end gen
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {S : Finset (Pl K)}
instance mFi (n : ℕ) : MeasurableSpace (RankinSelbergTheory.GF K n) := borel _
instance lgF (n : ℕ) : LG (RankinSelbergTheory.GF K n) := SimpleTraceFormula.Soft.locallyCompactGroup_finiteAdelicGL
instance mSi (n : ℕ) (S : Finset (Pl K)) : MeasurableSpace (FiniteAdelicGLAwayFrom₂ n S) := borel _
instance lgS (n : ℕ) (S : Finset (Pl K)) : LG (FiniteAdelicGLAwayFrom₂ n S) := SimpleTraceFormula.Soft.locallyCompactGroup_glAwayFromS S
instance nontrivial_finiteAdeles : Nontrivial (FiniteAdeles₄ K) := by
  obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl K) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  exact (ev v).domain_nontrivial
def CpS (ℓ : ℕ) : Set (RankinSelbergTheory.GF K (j + 1)) := {x | HasDenominatorWithInverse ℓ x}
theorem dn_cpt {ℓ : ℕ} (h0 : 0 < ℓ) : IsCompact {y : FiniteAdeles₄ K | HasDenominator₂ ℓ y} := by
  have u : (algebraMap K (FiniteAdeles₄ K) (ℓ : K)⁻¹) * (ℓ : FiniteAdeles₄ K) = 1 := by
    rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)) ℓ, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h0.ne'), map_one]
  have e : {y : FiniteAdeles₄ K | HasDenominator₂ ℓ y} = (fun z => algebraMap K (FiniteAdeles₄ K) (ℓ : K)⁻¹ * z) '' (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
    ext y; constructor
    · intro hy
      refine ⟨_, hy, ?_⟩
      show algebraMap K (FiniteAdeles₄ K) (ℓ : K)⁻¹ * ((ℓ : FiniteAdeles₄ K) * y) = y
      rw [← mul_assoc, u, one_mul]
    · rintro ⟨z, hz, rfl⟩
      have : (ℓ : FiniteAdeles₄ K) * (algebraMap K (FiniteAdeles₄ K) (ℓ : K)⁻¹ * z) = z := by rw [← mul_assoc, mul_comm (ℓ : FiniteAdeles₄ K), u, one_mul]
      show (ℓ : FiniteAdeles₄ K) * _ ∈ IntegralFiniteAdeles₃ K
      rw [this]; exact hz
  rw [e]
  exact AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.image (continuous_const.mul continuous_id)
theorem isCompact_boundedDenominatorSet {ℓ : ℕ} (h0 : 0 < ℓ) : IsCompact (CpS (K := K) (j := j) ℓ) := by
  have := SymplecticTransfer.gl_closedEmb (ι := Fin (j + 1)) (A := FiniteAdeles₄ K) |>.isCompact_preimage ((LocalHarmonicAnalysis.Red.ent_cpt (dn_cpt (K := K) h0)).prod (LocalHarmonicAnalysis.Red.ent_cpt (dn_cpt (K := K) h0)))
  convert this using 1
  ext x
  exact ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
theorem majorant_eq_height_mul_indicator (R ℓ : ℕ) (s : G K (j + 1)) : cT R ℓ s = hSI s.1 ^ (-(R : ℝ)) * (CpS ℓ).indicator (fun _ => (1 : ℝ)) s.2 := by
  unfold cT
  by_cases h : HasDenominatorWithInverse ℓ s.2
  · rw [if_pos h, indicator_of_mem (show s.2 ∈ CpS ℓ from h), mul_one]; rfl
  · rw [if_neg h, indicator_of_notMem (show s.2 ∉ CpS ℓ from h), mul_zero]
theorem exists_integrable_height_rpow_neg : ∃ R : ℕ, Integrable (fun g : RankinSelbergTheory.ArchimedeanGL₃ K (j + 1) => hSI g ^ (-(R : ℝ))) (Measure.haar : Measure (RankinSelbergTheory.ArchimedeanGL₃ K (j + 1))) := by
  obtain ⟨R, hR⟩ := h2I (K := K) (n := j + 1)
  refine ⟨R, ?_⟩
  have mm : Measurable fun g : RankinSelbergTheory.ArchimedeanGL₃ K (j + 1) => hSI g ^ (-(R : ℝ)) := hSI_cont.measurable.pow_const _
  refine ⟨mm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun g => Real.rpow_nonneg (zero_le_one.trans (hSI_one g)) _)]
  exact hR _
theorem integrable_majorant_haar {R ℓ : ℕ} (hR : Integrable (fun g : RankinSelbergTheory.ArchimedeanGL₃ K (j + 1) => hSI g ^ (-(R : ℝ))) (Measure.haar : Measure (RankinSelbergTheory.ArchimedeanGL₃ K (j + 1)))) (h0 : 0 < ℓ)
    (μ' : Measure (G K (j + 1))) [μ'.IsHaarMeasure] : Integrable (cT R ℓ) μ' := by
  have := int_prod (H := G K (j + 1)) (A := RankinSelbergTheory.ArchimedeanGL₃ K (j + 1)) (B := RankinSelbergTheory.GF K (j + 1)) (ContinuousMulEquiv.refl _) μ' Measure.haar Measure.haar hR (isCompact_boundedDenominatorSet (K := K) h0)
  refine this.congr (Eventually.of_forall fun s => ?_)
  exact (majorant_eq_height_mul_indicator R ℓ s).symm
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G em Lev wt)
open SimpleTraceFormula (cp FiniteAdelicGLAwayFrom₂ LG)
theorem map_haar {H A : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
    (e : H ≃ₜ* A) (m : Measure A) [m.IsHaarMeasure] : (m.map e.symm).IsHaarMeasure := e.symm.isHaarMeasure_map _
theorem meas_e {H A : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
    (e : H ≃ₜ* A) : Measurable e.symm := e.symm.continuous.measurable
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {S : Finset (Pl K)}
abbrev GLAwayFromPlaces (K : Type) [Field K] [NumberField K] (j : ℕ) (S : Finset (Pl K)) := RankinSelbergTheory.ArchimedeanGL₃ K (j + 1) × FiniteAdelicGLAwayFrom₂ (j + 1) S
abbrev GLAtPlaces (j : ℕ) (S : Finset (Pl K)) := ∀ v : S, GLv (Fin (j + 1)) v.1
abbrev Sp (j : ℕ) (S : Finset (Pl K)) := RankinSelbergTheory.GF K (j + 1) ≃ₜ* FiniteAdelicGLAwayFrom₂ (j + 1) S × GLAtPlaces j S
def Psi (e : Sp j S) : G K (j + 1) ≃ₜ* GLAwayFromPlaces K j S × GLAtPlaces j S where
  toFun x := ((x.1, (e x.2).1), (e x.2).2)
  invFun y := (y.1.1, e.symm (y.1.2, y.2))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp [map_mul]
  continuous_toFun := by
    have c := e.continuous.comp (continuous_snd (X := RankinSelbergTheory.ArchimedeanGL₃ K (j + 1)) (Y := RankinSelbergTheory.GF K (j + 1)))
    exact (continuous_fst.prodMk (continuous_fst.comp c)).prodMk (continuous_snd.comp c)
  continuous_invFun := by
    exact (continuous_fst.comp continuous_fst).prodMk (e.symm.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
def sg (y : GLAwayFromPlaces K j S) : G K (j + 1) := (y.1, y.2.1)
theorem continuous_awayInclusion : Continuous (sg : GLAwayFromPlaces K j S → G K (j + 1)) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
def AwayCutoffSet (K : Type) [Field K] [NumberField K] (j : ℕ) (S : Finset (Pl K)) : Set (GLAwayFromPlaces K j S) :=
  {y | (∀ w, y.1.1 w ∈ ArchimedeanCutoffSet ℝ j) ∧ (∀ w, y.1.2 w ∈ ArchimedeanCutoffSet ℂ j) ∧ ∀ v ∉ S, cp v y.2.1 ∈ FinitePlaceCutoffSet v j}
theorem isClosed_awayCutoffSet : IsClosed (AwayCutoffSet K j S) := by
  have e : AwayCutoffSet K j S = {y | y.1 ∈ (Set.pi univ fun _ => ArchimedeanCutoffSet ℝ j) ×ˢ (Set.pi univ fun _ => ArchimedeanCutoffSet ℂ j)} ∩ ⋂ v, ⋂ _ : v ∉ S, {y | cp v y.2.1 ∈ FinitePlaceCutoffSet v j} := by
    ext y; simp [AwayCutoffSet, and_assoc]
  rw [e]
  refine (((isClosed_set_pi fun _ _ => SA_closed).prod (isClosed_set_pi fun _ _ => SA_closed)).preimage continuous_fst).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_SV.preimage (((SimpleTraceFormula.soft K (j + 1)).continuousLocalComponent v).comp
      (continuous_subtype_val.comp continuous_snd)))
variable (K j S) in
def mA : Measure (GLAwayFromPlaces K j S) := (Measure.haar).prod Measure.haar
variable (j S) in
def mB : Measure (GLAtPlaces (K := K) j S) := Measure.pi fun v : S => mV v.1 (j + 1)
instance : (mA K j S).IsHaarMeasure := prod_haar _ _
instance sgV {v : Pl K} {n : ℕ} : SigmaFinite (mV v n) := sigmaFinite_of_isHaarMeasure _
instance : (mB (K := K) j S).IsHaarMeasure := pi_haar _
instance sgN {v : Pl K} : SigmaFinite (localSectionMeasure v j) := by unfold localSectionMeasure; infer_instance
instance sfA : SFinite (mA K j S) := sfinite_of_isHaarMeasure _
instance sfB : SFinite (mB (K := K) j S) := sfinite_of_isHaarMeasure _
variable (K j S) in
def nuA : Measure (GLAwayFromPlaces K j S) := (mA K j S).restrict (AwayCutoffSet K j S)
variable (j S) in
def productSectionMeasure : Measure (GLAtPlaces (K := K) j S) := Measure.pi fun v : S => localSectionMeasure v.1 j
instance : SFinite (nuA K j S) := by unfold nuA; infer_instance
instance : SFinite (productSectionMeasure (K := K) j S) := by unfold productSectionMeasure; infer_instance
theorem localComponent_symm_of_mem {e : Sp j S} (he : SimpleTraceFormula.IsSpl S e) (y : FiniteAdelicGLAwayFrom₂ (j + 1) S) (z : GLAtPlaces j S) (v : S) : cp v.1 (e.symm (y, z)) = z v := by
  have := (he (e.symm (y, z))).1 v
  rw [ContinuousMulEquiv.apply_symm_apply] at this
  exact this.symm
theorem localComponent_symm_of_not_mem {e : Sp j S} (he : SimpleTraceFormula.IsSpl S e) (y : FiniteAdelicGLAwayFrom₂ (j + 1) S) (z : GLAtPlaces j S) {v : Pl K} (hv : v ∉ S) : cp v (e.symm (y, z)) = cp v y.1 := by
  have := (he (e.symm (y, z))).2 v hv
  rw [ContinuousMulEquiv.apply_symm_apply] at this
  exact this.symm
theorem pre_Sig {e : Sp j S} (he : SimpleTraceFormula.IsSpl S e) : (Psi e).symm ⁻¹' AdelicCutoffSet K j = AwayCutoffSet K j S ×ˢ Set.pi univ fun v : S => FinitePlaceCutoffSet v.1 j := by
  ext ⟨y, z⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, fun v hv => ?_⟩, fun v _ => ?_⟩
    · have := h3 v
      rwa [show (((Psi e).symm (y, z)).2) = e.symm (y.2, z) from rfl, localComponent_symm_of_not_mem he _ _ hv] at this
    · have := h3 v.1
      rwa [show (((Psi e).symm (y, z)).2) = e.symm (y.2, z) from rfl, localComponent_symm_of_mem he] at this
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, fun v => ?_⟩
    show cp v (e.symm (y.2, z)) ∈ _
    by_cases hv : v ∈ S
    · rw [localComponent_symm_of_mem he y.2 z ⟨v, hv⟩]; exact h4 ⟨v, hv⟩ trivial
    · rw [localComponent_symm_of_not_mem he _ _ hv]; exact h3 v hv
theorem nu_dec (μ' : Measure (G K (j + 1))) [μ'.IsHaarMeasure] (μ : Measure (G K j)) [μ.IsHaarMeasure] {e : Sp j S} (he : SimpleTraceFormula.IsSpl S e) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ nuG μ' μ = c • ((nuA K j S).prod (productSectionMeasure j S)).map (Psi e).symm := by
  have hm : ((mA K j S).prod (mB j S)).IsHaarMeasure := prod_haar _ _
  have h0 : (((mA K j S).prod (mB j S)).map (Psi e).symm).IsHaarMeasure := map_haar (Psi e) _
  have e1 := Measure.isMulLeftInvariant_eq_smul μ' (((mA K j S).prod (mB j S)).map (Psi e).symm)
  have mp : Measurable (Psi e).symm := meas_e (Psi e)
  have e3 : (mB (K := K) j S).restrict (Set.pi univ fun v : S => FinitePlaceCutoffSet v.1 j) = productSectionMeasure j S := Measure.restrict_pi_pi _ _
  have e2 : (((mA K j S).prod (mB j S)).map (Psi e).symm).restrict (AdelicCutoffSet K j) = ((nuA K j S).prod (productSectionMeasure j S)).map (Psi e).symm := by
    rw [Measure.restrict_map mp isClosed_adelicCutoffSet.measurableSet, pre_Sig he, ← Measure.prod_restrict, e3]
    rfl
  refine ⟨(μ (OmG K j)⁻¹)⁻¹ * (Measure.haarScalarFactor μ' (((mA K j S).prod (mB j S)).map (Psi e).symm) : ℝ≥0∞),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (measure_OmG_inv_ne_zero_and_ne_top μ).1) ENNReal.coe_ne_top, ?_⟩
  unfold nuG
  conv_lhs => rw [e1]
  rw [Measure.restrict_smul, e2, ENNReal.smul_def, smul_smul]
theorem cp_eq_one_of_mem_GS (y : FiniteAdelicGLAwayFrom₂ (j + 1) S) {v : Pl K} (hv : v ∈ S) : cp v y.1 = 1 := by
  have := y.2
  simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf] at this
  exact this v hv
theorem one_mem_finitePlaceCutoffSet (v : Pl K) : (1 : GLv (Fin (j + 1)) v) ∈ FinitePlaceCutoffSet v j :=
  ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simp⟩
theorem auxElement_mem {y : GLAwayFromPlaces K j S} (hy : y ∈ AwayCutoffSet K j S) : sg y ∈ AdelicCutoffSet K j := by
  refine ⟨hy.1, hy.2.1, fun v => ?_⟩
  by_cases hv : v ∈ S
  · rw [show (sg y).2 = y.2.1 from rfl, cp_eq_one_of_mem_GS y.2 hv]; exact one_mem_finitePlaceCutoffSet v
  · exact hy.2.2 v hv
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem integrable_majorant_away {R ℓ : ℕ} (hR : Integrable (fun g : RankinSelbergTheory.ArchimedeanGL₃ K (j + 1) => hSI g ^ (-(R : ℝ))) (Measure.haar : Measure (RankinSelbergTheory.ArchimedeanGL₃ K (j + 1)))) (h0 : 0 < ℓ) :
    Integrable (fun y => cT R ℓ (sg y)) (nuA K j S) := by
  have hC : IsCompact ((Subtype.val : FiniteAdelicGLAwayFrom₂ (j + 1) S → RankinSelbergTheory.GF K (j + 1)) ⁻¹' CpS ℓ) :=
    (SimpleTraceFormula.Soft.isClosed_glAwayFromS S).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_boundedDenominatorSet h0)
  have sf : SFinite (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ (j + 1) S)) := sfinite_of_isHaarMeasure _
  have g := hR.mul_prod (ν := (Measure.haar : Measure (FiniteAdelicGLAwayFrom₂ (j + 1) S))) ((integrableOn_const (C := (1 : ℝ)) hC.measure_lt_top.ne).integrable_indicator hC.measurableSet)
  refine (g.restrict (s := AwayCutoffSet K j S)).congr (Eventually.of_forall fun y => ?_)
  show _ = cT R ℓ (sg y)
  rw [majorant_eq_height_mul_indicator]
  rfl
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField Classical ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG eV φK)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃ IdeleGroup₃ adelicDet jIH)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G em Lev wt)
open SimpleTraceFormula (cp FiniteAdelicGLAwayFrom₂ LG)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {S : Finset (Pl K)}
theorem emb_e {H A : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
    (e : H ≃ₜ* A) : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
theorem fac_int {μ' : Measure (G K (j + 1))} {μ : Measure (G K j)} {e : Sp j S} (he : SimpleTraceFormula.IsSpl S e) {c : ℝ≥0∞}
    (hc : nuG μ' μ = c • ((nuA K j S).prod (productSectionMeasure j S)).map (Psi e).symm) (f : ∀ v : Pl K, GLv (Fin (j + 1)) v → ℂ) (F : G K (j + 1) → ℂ)
    (hF : ∀ s s' : G K (j + 1), s.1 = s'.1 → (∀ v ∉ S, cp v s.2 = cp v s'.2) → F s = F s') :
    ∫ s, (∏ v ∈ S, f v (cp v s.2)) * F s ∂nuG μ' μ = (∏ v ∈ S, ∫ x, f v x ∂localSectionMeasure v j) * ∫ y, F (sg y) ∂(c • nuA K j S) := by
  rw [hc, integral_smul_measure, integral_smul_measure, (emb_e (Psi e)).integral_map]
  have e1 : ∀ w : GLAwayFromPlaces K j S × GLAtPlaces j S, (∏ v ∈ S, f v (cp v ((Psi e).symm w).2)) * F ((Psi e).symm w) =
      F (sg w.1) * ∏ v : S, f v.1 (w.2 v) := fun w => by
    have a1 : (∏ v ∈ S, f v (cp v ((Psi e).symm w).2)) = ∏ v : S, f v.1 (w.2 v) := by
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [show ((Psi e).symm w).2 = e.symm (w.1.2, w.2) from rfl, localComponent_symm_of_mem he]
    have a2 : F ((Psi e).symm w) = F (sg w.1) := hF _ _ rfl fun v hv => by
      rw [show ((Psi e).symm w).2 = e.symm (w.1.2, w.2) from rfl, localComponent_symm_of_not_mem he _ _ hv]; rfl
    rw [a1, a2, mul_comm]
  simp only [e1]
  rw [integral_prod_mul (fun y => F (sg y)) (fun z : GLAtPlaces j S => ∏ v : S, f v.1 (z v))]
  have e2 : ∫ z : GLAtPlaces j S, ∏ v : S, f v.1 (z v) ∂productSectionMeasure j S = ∏ v ∈ S, ∫ x, f v x ∂localSectionMeasure v j := by
    rw [← Finset.prod_coe_sort S (fun v => ∫ x, f v x ∂localSectionMeasure v j)]
    exact integral_fintype_prod_eq_prod (fun v : S => f v.1)
  rw [e2, Complex.real_smul, Complex.real_smul]
  ring
def th (C : UnitaryIdeleCharacterPair K) : IdeleGroup₃ K →* ℂˣ := C.χ₁ / C.χ₂
theorem mu_th (C : UnitaryIdeleCharacterPair K) {n : ℕ} (s : G K n) : C.mu s = (th C (adelicDet s) : ℂ) := by
  simp [UnitaryIdeleCharacterPair.mu, th, Units.val_div_eq_div_val]
theorem muv_eq_th_jIH_det (C : UnitaryIdeleCharacterPair K) {n : ℕ} {v : Pl K} (x : GLv (Fin n) v) : localDetCharacterRatio C x = (th C (jIH v (GeneralLinearGroup.det x)) : ℂ) := by
  simp [localDetCharacterRatio, th, Units.val_div_eq_div_val, jIH]
def PS (S : Finset (Pl K)) {n : ℕ} (g : RankinSelbergTheory.GF K n) : IdeleGroup₃ K := ∏ v ∈ S, jIH v (GeneralLinearGroup.det (cp v g))
theorem mu_split (C : UnitaryIdeleCharacterPair K) {n : ℕ} (s : G K n) : C.mu s = (∏ v ∈ S, localDetCharacterRatio C (cp v s.2)) * (th C (adelicDet s / PS S s.2) : ℂ) := by
  have e : (∏ v ∈ S, localDetCharacterRatio C (cp v s.2)) = (th C (PS S s.2) : ℂ) := by
    simp only [muv_eq_th_jIH_det, PS, map_prod, Units.coe_prod]
  rw [e, ← Units.val_mul, ← map_mul, mul_div_cancel, mu_th]
def IdeleComponent (w : Pl K) : IdeleGroup₃ K →* (Fv K w)ˣ := (Units.map (ev w).toMonoidHom).comp (MonoidHom.snd _ _)
theorem Ew_jIH_self (w : Pl K) (x) : IdeleComponent w (jIH w x) = x := Units.ext (AutomorphicRepresentationsGL.ev_update_self w 1 x.val)
theorem Ew_jIH_of_ne {w v : Pl K} (h : w ≠ v) (x) : IdeleComponent w (jIH v x) = 1 := Units.ext (by
  show ev w (AutomorphicRepresentationsGL.upd v 1 x.val) = 1
  rw [AutomorphicRepresentationsGL.ev_update_ne h, map_one])
theorem Ew_PS_of_mem {n : ℕ} (g : RankinSelbergTheory.GF K n) {w : Pl K} (h : w ∈ S) : IdeleComponent w (PS S g) = GeneralLinearGroup.det (cp w g) := by
  rw [PS, map_prod, Finset.prod_eq_single w (fun v _ hv => Ew_jIH_of_ne hv.symm _) (fun hn => absurd h hn), Ew_jIH_self]
theorem Ew_PS_of_not_mem {n : ℕ} (g : RankinSelbergTheory.GF K n) {w : Pl K} (h : w ∉ S) : IdeleComponent w (PS S g) = 1 := by
  rw [PS, map_prod]
  exact Finset.prod_eq_one fun v hv => Ew_jIH_of_ne (fun e : w = v => h (by rw [e]; exact hv)) _
theorem Ew_detA_eq_det_cp {n : ℕ} (s : G K n) (w : Pl K) : IdeleComponent w (adelicDet s) = GeneralLinearGroup.det (cp w s.2) :=
  Units.ext (RingHom.map_det (ev w) s.2.val)
theorem projPlaces_fst {n : ℕ} (g : RankinSelbergTheory.GF K n) : (PS S g).1 = 1 := by
  rw [PS, Prod.fst_prod]
  exact Finset.prod_eq_one fun v _ => rfl
theorem dp_eq {n : ℕ} {s s' : G K n} (h1 : s.1 = s'.1) (h2 : ∀ v ∉ S, cp v s.2 = cp v s'.2) : adelicDet s / PS S s.2 = adelicDet s' / PS S s'.2 := by
  refine Prod.ext ?_ (Units.ext (AutomorphicRepresentationsGL.ext_ev fun w => ?_))
  · rw [Prod.fst_div, Prod.fst_div, projPlaces_fst, projPlaces_fst]
    show (adelicDet s).1 / 1 = (adelicDet s').1 / 1
    have : (adelicDet s).1 = (adelicDet s').1 := by
      unfold adelicDet; simp only [h1]
    rw [this]
  · have key : IdeleComponent w (adelicDet s / PS S s.2) = IdeleComponent w (adelicDet s' / PS S s'.2) := by
      rw [map_div, map_div, Ew_detA_eq_det_cp, Ew_detA_eq_det_cp]
      by_cases hw : w ∈ S
      · rw [Ew_PS_of_mem _ hw, Ew_PS_of_mem _ hw, div_self', div_self']
      · rw [Ew_PS_of_not_mem _ hw, Ew_PS_of_not_mem _ hw, h2 w hw]
    exact congrArg Units.val key
theorem projPlaces_eq_one {n : ℕ} {g : RankinSelbergTheory.GF K n} (h : ∀ v ∈ S, cp v g = 1) : PS S g = 1 := by
  rw [PS]
  exact Finset.prod_eq_one fun v hv => by rw [h v hv, map_one, map_one]
theorem cv_act_jG_yd (s : G K (j + 1)) (a b : Kˣ) (p : X (AdeleRingProduct K) j) (v : Pl K) :
    cv v (act (jG s) (yd (uA a) (uA b) p)) = act (cp v s.2) (yd (uv v a) (uv v b) (cv v p)) := by
  have := act_map (eV v) (jG s) (yd (uA a) (uA b) p)
  rw [mX_yd_eq_yd_map] at this
  exact this
theorem xI_eq {n : ℕ} {s s' : G K n} (h : s.1 = s'.1) : xI s = xI s' := Units.ext (Matrix.ext fun a b => by
  show (((fun w => (s.1.1 w).val a b, fun w => (s.1.2 w).val a b) : ArchimedeanCompletionProduct K)) = (((fun w => (s'.1.1 w).val a b, fun w => (s'.1.2 w).val a b) : ArchimedeanCompletionProduct K))
  rw [h])
theorem Phi_eq {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} (hΦ : Away S Φ) (a b : Kˣ) {s s' : G K (j + 1)} {p p' : X (AdeleRingProduct K) j} (h1 : s.1 = s'.1) (hp1 : RankinSelbergTheory.inf p = RankinSelbergTheory.inf p')
    (h2 : ∀ v ∉ S, cp v s.2 = cp v s'.2) (hp2 : ∀ v ∉ S, cv v p = cv v p') :
    Φ (act (jG s) (yd (uA a) (uA b) p)) = Φ (act (jG s') (yd (uA a) (uA b) p')) := by
  refine hΦ.1 _ _ ?_ fun v hv => ?_
  · rw [inf_q, inf_q, xI_eq h1, hp1]
  · rw [cv_act_jG_yd, cv_act_jG_yd, h2 v hv, hp2 v hv]
theorem sch_tn_one1 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Pl K)) {D : RankinSelbergTheory.AdelicRowVector K ι → ℂ} (h : IsAdelicSchwartzBruhat D) : IsAdelicSchwartzBruhat (tn S unitBallIndicator D) := by
  obtain ⟨L, L0, h1, h2, h3, h4⟩ := h
  have hz : ∀ p : RankinSelbergTheory.AdelicRowVector K ι, ‖∏ v ∈ S, unitBallIndicator v (cv v p)‖ ≤ 1 := fun p => by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    unfold unitBallIndicator; split_ifs <;> simp
  refine ⟨L, L0, fun p hp => h1 p (right_ne_zero_of_mul hp), fun a b c hc => ?_, fun b => ?_, fun m N => ?_⟩
  · have e : ∀ v, unitBallIndicator v (cv v (jn a fun i => b i + (L : FiniteAdeles₄ K) * c i)) = unitBallIndicator v (cv v (jn a b)) := fun v => by
      have iff : ‖cv v (jn a fun i => b i + (L : FiniteAdeles₄ K) * c i)‖ ≤ 1 ↔ ‖cv v (jn a b)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
        refine forall_congr' fun i => ?_
        have u : ‖ev v ((L : FiniteAdeles₄ K) * c i)‖ ≤ 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 (mul_mem (natCast_mem _ L) (hc i)) v
        show ‖ev v (b i + (L : FiniteAdeles₄ K) * c i)‖ ≤ 1 ↔ ‖ev v (b i)‖ ≤ 1
        rw [map_add]
        constructor
        · intro t
          have := IsUltrametricDist.norm_add_le_max (ev v (b i) + ev v ((L : FiniteAdeles₄ K) * c i)) (-ev v ((L : FiniteAdeles₄ K) * c i))
          rw [add_neg_cancel_right, norm_neg] at this
          exact this.trans (max_le t u)
        · intro t
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le t u)
      unfold unitBallIndicator
      simp only [iff]
    simp only [tn, e, h2 a b c hc]
  · have e : (fun a => tn S unitBallIndicator D (jn a b)) = fun a => (∏ v ∈ S, unitBallIndicator v (cv v (jn 0 b))) * D (jn a b) := funext fun a => rfl
    rw [e]
    exact contDiff_const.mul (h3 b)
  · obtain ⟨C, hC⟩ := h4 m N
    refine ⟨C, fun a b => ?_⟩
    have e : (fun a => tn S unitBallIndicator D (jn a b)) = fun a => D (jn a b) * ∏ v ∈ S, unitBallIndicator v (cv v (jn 0 b)) := funext fun a => by
      rw [tn, mul_comm]; rfl
    rw [e]
    exact (norm_iteratedFDeriv_mul_const_le (h3 b) (hz _) m a).trans (hC a b)
def gB (v : Pl K) (R : ℝ) (x : X (Fv K v) (j + 1)) : ℂ := if ‖x‖ ≤ R then 1 else 0
theorem lcc_gB {v : Pl K} {R : ℝ} (hR : 0 < R) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (gB (j := j) v R) := by
  have e : {x : X (Fv K v) (j + 1) | ‖x‖ ≤ R} = ⋂ i, (fun x : X (Fv K v) (j + 1) => x i) ⁻¹' Metric.closedBall 0 R := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, mem_preimage, mem_closedBall_zero_iff]
    exact pi_norm_le_iff_of_nonneg hR.le
  have o : IsOpen {x : X (Fv K v) (j + 1) | ‖x‖ ≤ R} := by
    rw [e]
    exact isOpen_iInter_of_finite fun i => (IsUltrametricDist.isOpen_closedBall _ hR.ne').preimage (continuous_apply i)
  have cl : IsClosed {x : X (Fv K v) (j + 1) | ‖x‖ ≤ R} := isClosed_le continuous_norm continuous_const
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_closedBall (0 : X (Fv K v) (j + 1)) R) fun x hx => ?_⟩
  · by_cases hx : ‖x‖ ≤ R
    · filter_upwards [o.mem_nhds hx] with y hy
      simp only [gB, if_pos hx]; exact if_pos hy
    · filter_upwards [cl.isOpen_compl.mem_nhds hx] with y hy
      simp only [gB, if_neg hx]; exact if_neg hy
  · exact if_neg (by simpa using hx)
theorem exists_norm_yd_le {v : Pl K} (a b : (Fv K v)ˣ) : ∃ R : ℝ, 0 < R ∧ ∀ p : X (Fv K v) j, ‖p‖ ≤ 1 → ‖yd a b p‖ ≤ R := by
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : X (Fv K v) j) 1).image (continuous_yd a b)).isBounded.subset_closedBall 0
  refine ⟨max r 1, by positivity, fun p hp => ?_⟩
  have := hr (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hp))
  exact (mem_closedBall_zero_iff.1 this).trans (le_max_left _ _)
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ENNReal Pointwise NumberField Classical ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.OrbitalIntegralDescent
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG adelicMatrixHom₂ tG eV φK)
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ ev GA IntegralFiniteAdeles₃ IdeleGroup₃ adelicDet jIH)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (G em Lev wt)
open SimpleTraceFormula (cp FiniteAdelicGLAwayFrom₂ LG)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {S : Finset (Pl K)}
theorem act_one {A : Type} [CommRing A] {n : ℕ} (p : X A n) : act 1 p = p := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> simp [act, mk, mt, rw, cl]
theorem mu_cont (C : UnitaryIdeleCharacterPair K) {n : ℕ} : Continuous (C.mu : G K n → ℂ) := by
  unfold UnitaryIdeleCharacterPair.mu
  exact (Units.continuous_val.comp (C.c₁.comp AutomorphicRepresentationsGL.continuous_adelicDet)).div (Units.continuous_val.comp (C.c₂.comp AutomorphicRepresentationsGL.continuous_adelicDet))
    fun s => Units.ne_zero _
theorem mu_le (C : UnitaryIdeleCharacterPair K) {n : ℕ} (s : G K n) : ‖C.mu s‖ ≤ 1 := by
  unfold UnitaryIdeleCharacterPair.mu; rw [norm_div, C.u₁, C.u₂]; simp
def DescendedFunction₂ (C : UnitaryIdeleCharacterPair K) (ρ : Measure (GLAwayFromPlaces K j S)) (a b : Kˣ) (Φ : X (AdeleRingProduct K) (j + 1) → ℂ) (p : X (AdeleRingProduct K) j) : ℂ :=
  ∫ y, Φ (act (jG (sg y)) (yd (uA a) (uA b) p)) * C.mu (sg y) ∂ρ
theorem descendedFunction_eq_of_eq_away (C : UnitaryIdeleCharacterPair K) (ρ : Measure (GLAwayFromPlaces K j S)) (a b : Kˣ) {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} (hΦ : Away S Φ) (p q : X (AdeleRingProduct K) j)
    (h1 : RankinSelbergTheory.inf p = RankinSelbergTheory.inf q) (h2 : ∀ v ∉ S, cv v p = cv v q) : DescendedFunction₂ C ρ a b Φ p = DescendedFunction₂ C ρ a b Φ q := by
  unfold DescendedFunction₂
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show Φ _ * _ = Φ _ * _
  rw [Phi_eq hΦ a b rfl h1 (fun _ _ => rfl) h2]
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem sch_tn_Dp_of_away (h : SchwartzBruhatCalculus) (C : UnitaryIdeleCharacterPair K) {ρ : Measure (GLAwayFromPlaces K j S)} {R : ℕ} (hsu : ∀ᵐ y ∂ρ, sg y ∈ AdelicCutoffSet K j)
    (hig : ∀ ℓ, 0 < ℓ → Integrable (fun y => cT R ℓ (sg y)) ρ) (a b : Kˣ) {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} (hΦ : Away S Φ) :
    IsAdelicSchwartzBruhat (tn S unitBallIndicator (DescendedFunction₂ C ρ a b Φ)) := by
  obtain ⟨hiff, hbd, -, -, htn⟩ := h.1 K (MatrixRowColumnIndex (j + 1))
  choose Rv Rv0 hRv using fun v : Pl K => exists_norm_yd_le (j := j) (uv v a) (uv v b)
  have hS3 : IsAdelicSchwartzBruhat (tn S (fun v => gB (j := j) v (Rv v)) Φ) := htn S _ Φ (fun v _ => lcc_gB (Rv0 v)) hΦ
  obtain ⟨L, L0, hSB⟩ := (hiff _).1 hS3
  obtain ⟨M, hM⟩ := hSB 0 0
  have bs : BorelSpace (GLAwayFromPlaces K j S) := (inferInstance : LG (GLAwayFromPlaces K j S)).toBorelSpace
  have om : OpensMeasurableSpace (GLAwayFromPlaces K j S) := BorelSpace.opensMeasurable
  have D3 := schwartz_descent_integral (ρ := ρ) (σ := sg) (R := R) continuous_awayInclusion.measurable hsu hig (uA a) (uA b) _ L0 hSB (hbd L 0 0 M _ L0 hM).1
    (fun y => C.mu (sg y)) ((mu_cont C).measurable.comp continuous_awayInclusion.measurable) (fun y => mu_le C _)
  have S1 := sch_tn_one1 S D3
  convert S1 using 1
  funext p
  unfold tn
  by_cases hp : ∀ v ∈ S, ‖cv v p‖ ≤ 1
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show Φ _ * _ = (tn S (fun v => gB (j := j) v (Rv v)) Φ _) * _
    congr 1
    have e : (∏ v ∈ S, gB (j := j) v (Rv v) (cv v (act (jG (sg y)) (yd (uA a) (uA b) p)))) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      rw [cv_act_jG_yd, show (sg y).2 = y.2.1 from rfl, cp_eq_one_of_mem_GS y.2 hv, act_one]
      exact if_pos (hRv v _ (hp v hv))
    rw [tn, e, one_mul]
  · push Not at hp
    obtain ⟨v, hv, hn⟩ := hp
    have z : (∏ v ∈ S, unitBallIndicator v (cv v p)) = 0 := Finset.prod_eq_zero hv (if_neg (not_le.2 hn))
    rw [z, zero_mul, zero_mul]
theorem Dp_tens {μ' : Measure (G K (j + 1))} {μ : Measure (G K j)} {e : Sp j S} (he : SimpleTraceFormula.IsSpl S e) {c : ℝ≥0∞}
    (hc : nuG μ' μ = c • ((nuA K j S).prod (productSectionMeasure j S)).map (Psi e).symm) (C : UnitaryIdeleCharacterPair K) (a b : Kˣ) {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} (hΦ : Away S Φ)
    (g : ∀ v : Pl K, X (Fv K v) (j + 1) → ℂ) (p : X (AdeleRingProduct K) j) :
    tn S (fun v => localDescent C (localSectionMeasure v j) (uv v a) (uv v b) (g v)) (DescendedFunction₂ C (c • nuA K j S) a b Φ) p =
      ∫ s, tn S g Φ (act (jG s) (yd (uA a) (uA b) p)) * C.mu s ∂nuG μ' μ := by
  have key := fac_int he hc (fun v x => g v (act x (yd (uv v a) (uv v b) (cv v p))) * localDetCharacterRatio C x)
    (fun s => Φ (act (jG s) (yd (uA a) (uA b) p)) * (th C (adelicDet s / PS S s.2) : ℂ)) (fun s s' h1 h2 => by
      show Φ _ * _ = Φ _ * _
      rw [Phi_eq hΦ a b h1 rfl h2 (fun _ _ => rfl), dp_eq h1 h2])
  have e1 : ∀ s : G K (j + 1), tn S g Φ (act (jG s) (yd (uA a) (uA b) p)) * C.mu s =
      (∏ v ∈ S, g v (act (cp v s.2) (yd (uv v a) (uv v b) (cv v p))) * localDetCharacterRatio C (cp v s.2)) *
        (Φ (act (jG s) (yd (uA a) (uA b) p)) * (th C (adelicDet s / PS S s.2) : ℂ)) := fun s => by
    rw [tn, mu_split (S := S) C s, Finset.prod_mul_distrib]
    simp only [cv_act_jG_yd]
    ring
  simp only [e1]
  rw [key]
  have e2 : ∀ y : GLAwayFromPlaces K j S, Φ (act (jG (sg y)) (yd (uA a) (uA b) p)) * (th C (adelicDet (sg y) / PS S (sg y).2) : ℂ) =
      Φ (act (jG (sg y)) (yd (uA a) (uA b) p)) * C.mu (sg y) := fun y => by
    have pz : PS S (sg y).2 = 1 := projPlaces_eq_one (g := (sg y).2) fun v hv => cp_eq_one_of_mem_GS y.2 hv
    rw [pz, div_one, mu_th]
  simp only [e2]
  rfl
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem adelicDescent_of_schwartzBruhatCalculus₂ (h : SchwartzBruhatCalculus) : AdelicDescent := by
  intro K _ _ j μ' μ S hμ' hμ
  obtain ⟨hiff, hbd, -, -, htn⟩ := h.1 K (MatrixRowColumnIndex (j + 1))
  obtain ⟨e, he⟩ := (SimpleTraceFormula.soft K (j + 1)).spl S
  obtain ⟨R, hR⟩ := exists_integrable_height_rpow_neg (K := K) (j := j)
  obtain ⟨c, cne, hc⟩ := nu_dec μ' μ he
  have bs : BorelSpace (GLAwayFromPlaces K j S) := (inferInstance : LG (GLAwayFromPlaces K j S)).toBorelSpace
  have om : OpensMeasurableSpace (GLAwayFromPlaces K j S) := BorelSpace.opensMeasurable
  have hsu : ∀ᵐ y ∂(c • nuA K j S), sg y ∈ AdelicCutoffSet K j := Measure.ae_smul_measure
    (ae_restrict_of_forall_mem (isClosed_awayCutoffSet (K := K) (j := j) (S := S)).measurableSet fun y hy => auxElement_mem hy) c
  have hig : ∀ ℓ, 0 < ℓ → Integrable (fun y => cT R ℓ (sg y)) (c • nuA K j S) := fun ℓ h0 => (integrable_majorant_away hR h0).smul_measure cne
  refine ⟨nuG μ' μ, fun v => localSectionMeasure v j, adelic_section_formula μ' μ, fun v _ => secL_nuV v j, fun C a b Φ hΦ => ?_⟩
  refine ⟨DescendedFunction₂ C (c • nuA K j S) a b Φ, ⟨descendedFunction_eq_of_eq_away C _ a b hΦ, sch_tn_Dp_of_away h C hsu hig a b hΦ⟩, fun g hg => ⟨fun p => Dp_tens he hc C a b hΦ g p, ?_⟩⟩
  have hS1 : IsAdelicSchwartzBruhat (tn S g Φ) := htn S g Φ hg hΦ
  obtain ⟨L, L0, hSB⟩ := (hiff _).1 hS1
  refine maj (ρ := nuG μ' μ) (σ := id) (R := R) ?_ (fun ℓ h0 => ?_) (uA a) (uA b) (tn S g Φ) L0 fun N => ?_
  · exact Measure.ae_smul_measure (ae_restrict_mem isClosed_adelicCutoffSet.measurableSet) _
  · exact ((integrable_majorant_haar hR h0 μ').restrict).smul_measure (ENNReal.inv_ne_top.2 (measure_OmG_inv_ne_zero_and_ne_top μ).1)
  · obtain ⟨M, hM⟩ := hSB 0 N
    exact ⟨M, (hbd L 0 N M _ L0 hM).2⟩
end CyclicBaseChange.E.OrbitalIntegralDescent
end
end
section
namespace CyclicBaseChange.E
theorem adelicDescent_of_schwartzBruhatCalculus (h : SchwartzBruhatCalculus) : AdelicDescent := OrbitalIntegralDescent.adelicDescent_of_schwartzBruhatCalculus₂ h
end CyclicBaseChange.E
end
section
namespace CyclicBaseChange.E
theorem geo : GeometricSide :=
  have i := sumT_absolutelyConvergent schLib
  have t := tIb schLib
  geo_of schLib (fCs schLib) (adelicDescent_of_schwartzBruhatCalculus schLib) (orbitSum_recursion schLib orbitSum_absolutelyConvergent) (sumT_recursion schLib i t) (eqG schLib orbitSum_absolutelyConvergent i t) rankZero_baseCase extF_holds
    (extR_of_extF schLib extF_holds) (sumT_reduction schLib i t) (orbitSum_duality schLib orbitSum_absolutelyConvergent) uLoc
end CyclicBaseChange.E
end
section
namespace CyclicBaseChange
theorem baseChange2 : BaseChangeGL2FiniteExtension := baseChange2_core (E.core Top.inn Top.o2.mb E.geo E.spec E.dualDatumExists_holds₂)
theorem baseChange2C : BaseChangeGL2CuspidalOfSymmetricPowers := baseChange2C_of baseChange2
end CyclicBaseChange
end
