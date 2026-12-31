import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.KahlerCharts
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.SmoothSeries

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext Topology
open Complex (I)
open scoped ContDiff InnerProductSpace

noncomputable section
namespace GeneralLinearForms.KahlerHodge.Frame
open VolumeStokes
variable {n : ℕ}

def ex (m : RealCoordinateIndex n → ℤ) (v : E n) : ℂ := Complex.exp (2 * Real.pi * I * ∑ j, (m j : ℂ) * re j v)

def cube (a : RealCoordinateIndex n → ℝ) : Set (RealCoordinateIndex n → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

theorem re_crd_apply (t : RealCoordinateIndex n → ℝ) (j) : re j (realCoordinateEquiv₂ n t) = t j := by rw [← realCoordinates_symm_apply]; simp

theorem transfer (a : RealCoordinateIndex n → ℝ) {φ : E n → ℂ} (h : ∀ t ∉ cube a, φ (realCoordinateEquiv₂ n t) = 0) {G : UnitAddTorus (RealCoordinateIndex n) → ℂ}
    (e : ∀ t ∈ cube a, G (fun i => t i) = φ (realCoordinateEquiv₂ n t)) :
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    ∫ x, G x = ∫ v, φ v ∂lebesgueMeasureCoordinates n := by
  have m : MeasurableSet (cube a) := by
    have : cube a = univ.pi fun i => Ioc (a i) (a i + 1) := by ext; simp [cube]
    rw [this]; exact .univ_pi fun _ => measurableSet_Ioc
  rw [UnitAddTorus.integral_preimage G a, lebesgue_eq_map_volume, MeasurableEmbedding.integral_map (f := realCoordinateEquiv₂ n) (realCoordinateEquiv₂ n).toHomeomorph.measurableEmbedding,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact setIntegral_congr_fun m e

theorem parseval (a : RealCoordinateIndex n → ℝ) {f g : E n → ℂ} (cf : Continuous f) (kf : HasCompactSupport f) (hf : ∀ t ∉ cube a, f (realCoordinateEquiv₂ n t) = 0)
    (cg : Continuous g) (kg : HasCompactSupport g) (hg : ∀ t ∉ cube a, g (realCoordinateEquiv₂ n t) = 0) :
    HasSum (fun m => conj (∫ v, conj (ex m v) * f v ∂lebesgueMeasureCoordinates n) * ∫ v, conj (ex m v) * g v ∂lebesgueMeasureCoordinates n) (∫ v, conj (f v) * g v ∂lebesgueMeasureCoordinates n) := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let p : UnitAddTorus (RealCoordinateIndex n) → E n := fun x => realCoordinateEquiv₂ n (UnitAddTorus.measurableEquivPiIoc a x).1
  have mp : Measurable p := (realCoordinateEquiv₂ n).continuous.measurable.comp (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc a).measurable)
  have hp (t) (ht : t ∈ cube a) : p (fun i => t i) = realCoordinateEquiv₂ n t :=
    congrArg (fun x => realCoordinateEquiv₂ n x.1) ((UnitAddTorus.measurableEquivPiIoc a).apply_symm_apply ⟨t, ht⟩)
  have key {f : E n → ℂ} (cf : Continuous f) (kf : HasCompactSupport f) (hf : ∀ t ∉ cube a, f (realCoordinateEquiv₂ n t) = 0) :
      ∃ F : Lp ℂ 2 (volume : Measure (UnitAddTorus (RealCoordinateIndex n))), F =ᵐ[volume] f ∘ p ∧ ∀ m, UnitAddTorus.mFourierCoeff F m = ∫ v, conj (ex m v) * f v ∂lebesgueMeasureCoordinates n := by
    obtain ⟨C, hC⟩ := cf.bounded_above_of_compact_support kf
    have l : MemLp (f ∘ p) 2 volume := .of_bound (cf.measurable.comp mp).aestronglyMeasurable C (.of_forall fun _ => hC _)
    refine ⟨l.toLp, l.coeFn_toLp, fun m => ?_⟩
    refine (integral_congr_ae (g := fun x => UnitAddTorus.mFourier (-m) x * f (p x)) (l.coeFn_toLp.mono fun x hx => by simp [hx])).trans ?_
    refine transfer a (fun t ht => by simp [hf t ht]) fun t ht => ?_
    rw [hp t ht, UnitAddTorus.mFourier_neg]
    congr 2
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ex, re_crd_apply, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; simp; ring
  obtain ⟨F, aF, eF⟩ := key cf kf hf
  obtain ⟨G, aG, eG⟩ := key cg kg hg
  have := UnitAddTorus.hasSum_prod_mFourierCoeff F G
  simp only [eF, eG] at this
  convert this using 1
  refine ((integral_congr_ae (g := fun x => conj (f (p x)) * g (p x)) ?_).trans (transfer a (fun t ht => by simp [hf t ht]) fun t ht => by rw [hp t ht])).symm
  filter_upwards [aF, aG] with x h1 h2
  simp [h1, h2]

theorem one_le_size (m : RealCoordinateIndex n → ℤ) : 1 ≤ size m := Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))

theorem sq_le (m : RealCoordinateIndex n → ℤ) (j) : 1 + (m j : ℝ) ^ 2 ≤ size m ^ 2 := by
  rw [size, Real.sq_sqrt (by positivity)]
  gcongr
  exact Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem summable_size : ∃ r : ℕ, Summable fun m : RealCoordinateIndex n → ℤ => (size m ^ r)⁻¹ := by
  classical
  have s : Summable fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹ := by
    refine (Real.summable_one_div_int_pow.2 one_lt_two).of_norm_bounded_eventually ?_
    filter_upwards [(finite_singleton 0).compl_mem_cofinite] with k hk
    have : (k : ℝ) ≠ 0 := by simpa using hk
    rw [Real.norm_of_nonneg (by positivity), one_div]
    gcongr; linarith
  refine ⟨2 * Fintype.card (RealCoordinateIndex n), .of_nonneg_of_le (fun m => by have := one_le_size m; positivity) (f := fun m => ∏ j, (1 + (m j : ℝ) ^ 2)⁻¹) (fun m => ?_) ?_⟩
  · rw [pow_mul, ← inv_pow, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    gcongr; exact sq_le m j
  · refine summable_of_sum_le (c := ∏ _j : RealCoordinateIndex n, ∑' k : ℤ, (1 + (k : ℝ) ^ 2)⁻¹) (fun m => by positivity) fun u => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun j => u.image (· j)) (fun m hm => ?_) fun _ _ _ => by positivity).trans ?_
    · exact Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem _ hm
    · rw [← Finset.prod_univ_sum (fun j => u.image (· j)) fun _ (k : ℤ) => (1 + (k : ℝ) ^ 2)⁻¹]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => s.sum_le_tsum _ fun _ _ => by positivity

theorem summable_rapid {c : (RealCoordinateIndex n → ℤ) → ℂ} (h : ∀ r : ℕ, ∃ C, ∀ m, size m ^ r * ‖c m‖ ≤ C) (k : ℕ) : Summable fun m => size m ^ k * ‖c m‖ := by
  obtain ⟨r, s⟩ := summable_size (n := n)
  obtain ⟨C, hC⟩ := h (r + k)
  refine .of_nonneg_of_le (fun m => by have := one_le_size m; positivity) (fun m => ?_) (s.mul_right C)
  have := one_le_size m
  rw [le_inv_mul_iff₀ (by positivity), ← mul_assoc, ← pow_add]
  exact hC m

theorem circ (k : ℕ) : iteratedDeriv k (fun s : ℝ => Complex.exp (s * I)) = fun s : ℝ => I ^ k * Complex.exp (s * I) := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext s
    rw [iteratedDeriv_succ, ih, ((((hasDerivAt_id' s).ofReal_comp.mul_const I).cexp).const_mul (I ^ k)).deriv]
    simp; ring

theorem ex_bound : ∃ C : ℝ, ∀ m : RealCoordinateIndex n → ℤ, ContDiff ℝ ∞ (ex m) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ex m) v‖ ≤ C ^ k * size m ^ k := by
  let p (j : RealCoordinateIndex n) : E n →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).comp (realCoordinateEquiv₂ n).symm.toContinuousLinearMap
  refine ⟨∑ j, 2 * Real.pi * ‖p j‖, fun m => ?_⟩
  let l := ∑ j, (2 * Real.pi * m j) • p j
  have e : ex m = (fun s : ℝ => Complex.exp (s * I)) ∘ l := by
    ext v; simp only [ex, l, p, Function.comp]; congr 1
    simp [realCoordinates_symm_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (s * I) := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  refine ⟨e ▸ s.comp l.contDiff, fun k v => ?_⟩
  rw [e, l.iteratedFDeriv_comp_right s v (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, circ, ← mul_pow]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, Complex.norm_exp_ofReal_mul_I, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  have : |(m j : ℝ)| ≤ size m := abs_le_of_sq_le_sq' (by linarith [sq_le m j]) (by linarith [one_le_size m]) |> abs_le.2
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, mul_right_comm]
  gcongr

theorem ex_smooth (m : RealCoordinateIndex n → ℤ) : ContDiff ℝ ∞ (ex m) := (ex_bound.choose_spec m).1

theorem ex_norm (m : RealCoordinateIndex n → ℤ) (v) : ‖ex m v‖ ≤ 1 := by simpa using (ex_bound.choose_spec m).2 0 v

theorem series_smooth {c : (RealCoordinateIndex n → ℤ) → ℂ} (h : ∀ r : ℕ, ∃ C, ∀ m, size m ^ r * ‖c m‖ ≤ C) : ContDiff ℝ ∞ fun v => ∑' m, c m • ex m v := by
  obtain ⟨C, hC⟩ := ex_bound (n := n)
  refine contDiff_tsum (v := fun k m => C ^ k * (size m ^ k * ‖c m‖)) (fun m => (hC m).1.const_smul _) (fun k _ => (summable_rapid h k).mul_left _) fun k m v _ => ?_
  rw [iteratedFDeriv_const_smul_apply' ((hC m).1.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, ← mul_assoc, mul_comm]
  gcongr
  exact (hC m).2 k v

theorem hasSum_fin {κ Z V : Type} [Fintype κ] [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V] {f : κ × Z → V} {s : κ → V}
    (h : ∀ k, HasSum (fun m => f (k, m)) (s k)) : HasSum f (∑ k, s k) := by
  classical
  have (k : κ) : HasSum (fun p : κ × Z => if p.1 = k then f p else 0) (s k) := by
    rw [← (Prod.mk_right_injective k).hasSum_iff]
    · simpa [Function.comp_def] using h k
    · intro p hp
      exact ite_eq_right fun e => hp ⟨p.2, by rw [← e]⟩
  simpa using hasSum_sum (s := Finset.univ) fun k _ => this k

end GeneralLinearForms.KahlerHodge.Frame
