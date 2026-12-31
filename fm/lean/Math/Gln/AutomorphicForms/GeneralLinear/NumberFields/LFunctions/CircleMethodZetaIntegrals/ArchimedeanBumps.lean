import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.AdelicTensorProducts
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.InverseTranspose
import Mathlib.Analysis.Fourier.FourierTransformDeriv

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace BoundAtInfinity
open Grand.Jacquet

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem deriv_family (μ : Measure V) [μ.IsAddHaarMeasure] {F : ℂ × V → ℂ} (hF : ContDiff ℝ ∞ F) {K : Set V} (hK : IsCompact K)
    (h0 : ∀ t, tsupport (fun y => F (t, y)) ⊆ K) (R : ℝ) (j : ℕ) :
    ∃ C, ∀ t : ℂ, ‖t‖ ≤ R → ∫ y, ‖iteratedFDeriv ℝ j (fun y => F (t, y)) y‖ ∂μ ≤ C := by
  have hj : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).prod hK).exists_bound_of_continuousOn (hF.continuous_iteratedFDeriv hj).continuousOn
  refine ⟨B * μ.real K, fun t ht => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y hy => ?_]
  · refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y hy => ?_)
    have e : (fun y => F (t, y)) = (fun p => F ((t, 0) + p)) ∘ ContinuousLinearMap.inr ℝ ℂ V := by funext y; simp
    rw [norm_norm, e, ContinuousLinearMap.iteratedFDeriv_comp_right _ (f := fun p => F ((t, 0) + p)) (hF.comp (contDiff_const.add contDiff_id)) _ hj,
      iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.norm_inr_le_one ℝ ℂ V)).trans (hB _ ⟨by simpa using ht, by simpa using hy⟩)
  · rw [norm_eq_zero]
    by_contra h
    exact hy (h0 t (support_iteratedFDeriv_subset j h))

theorem decay_family (μ : Measure V) [μ.IsAddHaarMeasure] (L : V →L[ℝ] V →L[ℝ] ℝ) (hL : ∀ w, ∃ v, ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ^ 2 ≤ L v w)
    {F : ℂ × V → ℂ} (hF : ContDiff ℝ ∞ F) {K : Set V} (hK : IsCompact K) (h0 : ∀ t, tsupport (fun y => F (t, y)) ⊆ K) (R : ℝ) (n : ℕ) :
    ∃ C, ∀ t : ℂ, ‖t‖ ≤ R → ∀ w, (1 + ‖w‖) ^ n * ‖∫ y, (Real.fourierChar (-L y w) : ℂ) * F (t, y) ∂μ‖ ≤ C := by
  choose C hC using deriv_family μ hF hK h0 R
  have key : ∀ m : ℕ, ∀ t : ℂ, ‖t‖ ≤ R → ∀ w, ‖w‖ ^ m * ‖∫ y, (Real.fourierChar (-L y w) : ℂ) * F (t, y) ∂μ‖ ≤
      2 ^ m * ∑ j ∈ Finset.range (m + 1), C j := by
    intro m t ht w
    have hs : ContDiff ℝ ∞ fun y => F (t, y) := hF.comp (contDiff_const.prodMk contDiff_id)
    have hc : HasCompactSupport fun y => F (t, y) := hK.of_isClosed_subset (isClosed_tsupport _) (h0 t)
    obtain ⟨v, hv, hw⟩ := hL w
    have := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le L (μ := μ) (K := 0) (N := ⊤) hs (fun k j hk _ => by
      obtain rfl : k = 0 := by simpa using hk
      simp only [pow_zero, one_mul]
      exact ((hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport (hc.iteratedFDeriv j)).norm)
      (k := 0) (n := m) (by simp) le_top v w
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.sum_product,
      Finset.sum_singleton, one_mul] at this
    have hS : ∑ j ∈ Finset.range (m + 1), ∫ y, ‖iteratedFDeriv ℝ j (fun y => F (t, y)) y‖ ∂μ ≤ ∑ j ∈ Finset.range (m + 1), C j :=
      Finset.sum_le_sum fun j _ => hC j t ht
    have hS0 : 0 ≤ ∑ j ∈ Finset.range (m + 1), ∫ y, ‖iteratedFDeriv ℝ j (fun y => F (t, y)) y‖ ∂μ := by positivity
    change _ * ‖∫ y, (Real.fourierChar (-L y w) : ℂ) * F (t, y) ∂μ‖ ≤ _ at this
    rcases (pow_nonneg (norm_nonneg w) m).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact mul_nonneg (by positivity) (hS0.trans hS)
    refine le_of_mul_le_mul_left ?_ h
    calc _ = (‖w‖ ^ 2) ^ m * ‖∫ y, (Real.fourierChar (-L y w) : ℂ) * F (t, y) ∂μ‖ := by ring
      _ ≤ _ := by gcongr; exact hw.trans (le_abs_self _)
      _ ≤ _ := this
      _ ≤ _ := by rw [mul_assoc]; gcongr
  refine ⟨2 ^ (n - 1) * (2 ^ 0 * ∑ j ∈ Finset.range (0 + 1), C j + 2 ^ n * ∑ j ∈ Finset.range (n + 1), C j), fun t ht w => ?_⟩
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg w) n) (norm_nonneg _)).trans ?_
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (by simpa using key 0 t ht w) (key n t ht w)) (by positivity)
end

def form (r : ℕ) (E : Type) [Field E] [NumberField E] : RealMat r r E →L[ℝ] RealMat r r E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (RealMat r r E) (mixedEmbedding.mixedSpace E) ℝ tr).comp
    (∑ p : Fin r × Fin r, (ContinuousLinearMap.mul ℝ (mixedEmbedding.mixedSpace E)).bilinearComp (.proj p) (.proj p.swap))

theorem form_apply (u w : RealMat r r E) : form r E u w = tr (∑ p : Fin r × Fin r, u p * w p.swap) := by
  simp [form]

theorem form_eq (ξ : Mat r r E) (u : RealMat r r E) : tr (ξ.map arch * of u.curry).trace = form r E u (realMat ξ) := by
  rw [form_apply, Matrix.trace_mul_comm, Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply, realMat]

theorem form_pos (w : RealMat r r E) : ∃ v, ‖v‖ ≤ ‖w‖ ∧ ‖w‖ ^ 2 ≤ form r E v w := by
  refine ⟨fun p => star (w p.swap), (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun p => ?_, (sq_le_tr_pi w).trans_eq ?_⟩
  · rw [norm_star]; exact norm_le_pi_norm w _
  · rw [form_apply, dotProduct, ← (Equiv.prodComm _ _).sum_comp]
    simp [mul_comm]

def tw (φ : RealMat r r E → ℂ) (t : ℂ) (u : RealMat r r E) : ℂ := φ u * Complex.exp (t * Real.log (mixedEmbedding.norm (square u).det))

theorem smooth_tw {φ : RealMat r r E → ℂ} (hφ : Bump φ) : ContDiff ℝ ∞ fun p : ℂ × RealMat r r E => tw φ p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases h : p.2 ∈ tsupport φ
  · have h1 : IsUnit (square p.2).det := (Matrix.isUnit_iff_isUnit_det _).1 (hφ.2.2 _ h)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × RealMat r r E => Real.log (mixedEmbedding.norm (square q.2).det)) p :=
      ContDiffAt.comp (g := fun y => Real.log (mixedEmbedding.norm y)) p (contDiffAt_logNorm h1) (contDiff_square.comp contDiff_snd).contDiffAt
    exact (hφ.1.comp contDiff_snd).contDiffAt.mul (contDiffAt_fst.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p h2)).cexp
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h)] with q hq
    simp only [tw]; rw [hq]; simp

theorem bump_mul {φ b : RealMat r r E → ℂ} (hφ : Bump φ) (h : ContDiff ℝ ∞ fun u => φ u * b u) : Bump fun u => φ u * b u :=
  ⟨h, hφ.2.1.mul_right, fun x hx => hφ.2.2 x (tsupport_mul_subset_left hx)⟩

theorem bump_tw {φ : RealMat r r E → ℂ} (hφ : Bump φ) (t : ℂ) : Bump (tw φ t) :=
  bump_mul hφ ((smooth_tw hφ).comp (contDiff_const.prodMk contDiff_id))

theorem bump_archMatrixCharacter_of_bump {φ : RealMat r r E → ℂ} (hφ : Bump φ) (ξ : Mat r r E) : Bump (archMatrixCharacterTwist φ ξ) := by
  refine bump_mul hφ (hφ.1.mul ?_)
  simp only [form_eq, Real.fourierChar_apply]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((form r E).flip (realMat ξ)).contDiff)).mul contDiff_const).cexp

theorem tw_real (φ : RealMat r r E → ℂ) (t : ℂ) {x : GA r E} (hx : x ∈ unitsOff r ∅) : tw φ t (realMat x.1) = φ (realMat x.1) * power t x := by
  rw [tw, ← detNorm_real hx, log_detNorm, power]; congr 2; push_cast; ring

theorem decay_tw {φ : RealMat r r E → ℂ} (hφ : Bump φ) (R : ℝ) (n : ℕ) : ∃ C, ∀ t : ℂ, ‖t‖ ≤ R → ∀ ξ X : Mat r r E,
    (1 + ‖realMat X - realMat ξ‖) ^ n * ‖∫ u, archMatrixCharacterTwist (archMatrixCharacterTwist (tw φ t) ξ) (-X) u‖ ≤ C := by
  have := borel_mixed (F := E)
  have := secondCountable_mixed (F := E)
  have := isAddHaar_arch (F := E) (ι := Fin r × Fin r)
  obtain ⟨C, hC⟩ := decay_family volume (form r E) form_pos (smooth_tw hφ) hφ.2.1.isCompact (fun t => tsupport_mul_subset_left) R n
  refine ⟨C, fun t ht ξ X => ?_⟩
  convert hC t ht (realMat X - realMat ξ) using 4
  funext u
  have : realMat (-X) = -realMat X := by funext p; simp [realMat]
  simp only [archMatrixCharacterTwist, form_eq, this, map_neg, map_sub, neg_sub]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]; ring

theorem zInf_tw (φ : RealMat r r E → ℂ) (ξ : Mat r r E) (s s' : ℂ) (f : GA r E → ℂ) :
    zInf (archMatrixCharacterTwist φ ξ) s f = zInf (archMatrixCharacterTwist (tw φ (s - s')) ξ) s' f := by
  funext g
  refine setIntegral_congr_fun isOpen_unitsOff.measurableSet fun x hx => ?_
  simp only [archMatrixCharacterTwist, tw_real φ _ hx]
  rw [show s + (r - 1) / 2 = (s - s') + (s' + (r - 1) / 2) by ring, power_add]; ring

theorem integrable_inf [NeZero r] {φ : RealMat r r E → ℂ} (hφ : Bump φ) (w : ℂ) :
    IntegrableOn (fun x : GA r E => power w x * φ (realMat x.1)) (unitsOff r ∅ : Subgroup (GA r E)) .haar := by
  have hb := bump_tw hφ (w - (r + 1))
  have h1 := integrable_power (LocalTensorProducts.bruhat_tens hb.1 hb.2.1 ∅ (a := fun _ _ => 0)
    fun v => ⟨IsLocallyConstant.const _, HasCompactSupport.zero⟩).rapid (z := r + 1) (by simp)
  refine h1.integrableOn.congr_fun (fun x hx => ?_) isOpen_unitsOff.measurableSet
  have : LocalTensorProducts.Off ∅ x.1 := (LocalTensorProducts.off_empty _).2 fun i j => (mem_unitsOff_empty.1 hx i j).1
  simp only [LocalTensorProducts.tens, tw_real φ _ hx, this, if_true, Finset.prod_empty, mul_one]
  rw [mul_left_comm, ← power_add, mul_comm]; congr 2; ring

theorem differentiable_zInf [NeZero r] {φ : RealMat r r E → ℂ} (hφ : Bump φ) {f : GA r E → ℂ} (hf : Bc f) (g : GA r E) :
    Differentiable ℂ fun s => zInf φ s f g := by
  obtain ⟨C, hC⟩ := hf.2
  have hc : Continuous fun x : GA r E => f (g * Spectrum.archGL (compArch x)) :=
    hf.1.comp (continuous_const.mul (Spectrum.continuous_archGL.comp continuous_compArch))
  have := differentiable_integral fun z => dominated_power (z := z) (.of_forall fun w =>
    Integrable.mul_bdd (integrable_inf hφ w) hc.aestronglyMeasurable (.of_forall fun x => hC _))
  have h2 := this.comp (f := fun s : ℂ => s + (r - 1) / 2) (by fun_prop)
  convert h2 using 2 with s
  simp only [zInf, Function.comp, mul_comm (power _ _)]

theorem zInf_smul (φ : RealMat r r E → ℂ) (s c : ℂ) (f : GA r E → ℂ) (g : GA r E) : zInf φ s (c • f) g = c * zInf φ s f g := by
  simp only [zInf, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext x; ring

theorem mero_eq {u : ℂ → ℂ} (hu : Meromorphic u) (h : FarRight fun s => u s = 0) {z : ℂ} (hz : ContinuousAt u z) : u z = 0 := by
  obtain ⟨σ, hσ⟩ := h
  have h1 : meromorphicOrderAt u (σ + 1 : ℝ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show σ < ((σ + 1 : ℝ) : ℂ).re by simp)] with s hs using hσ s hs
  have h2 : meromorphicOrderAt u z = ⊤ := by
    by_contra h2
    exact (show MeromorphicOn u Set.univ from fun x _ => hu x).meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ _) h2 h1
  rw [meromorphicOrderAt_eq_top_iff] at h2
  exact tendsto_nhds_unique (hz.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (EventuallyEq.symm h2))

end BoundAtInfinity
end GeneralLinearForms.Arcs
