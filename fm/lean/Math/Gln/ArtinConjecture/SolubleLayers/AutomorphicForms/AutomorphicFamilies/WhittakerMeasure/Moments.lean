import Mathlib
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal ComplexConjugate BoundedContinuousFunction
namespace ArtinSoluble.X.Fr.WhittakerMeasure
variable {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν ν' : Measure X} {μ : Measure Y} {f : ι → X → ℂ} {g : ι → Y → ℂ}

theorem enorm_sum (h : ∀ i, MemLp (f i) 2 ν) (s : Finset ι) (c : ι → ℂ) : ‖∑ i ∈ s, c i • (h i).toLp‖ₑ = eLpNorm (fun x => ∑ i ∈ s, c i * f i x) 2 ν := by
  refine (Lp.enorm_def _).trans (eLpNorm_congr_ae ?_)
  induction s using Finset.cons_induction with
  | empty => exact Lp.coeFn_zero ℂ 2 ν
  | cons i s _ ih => simp only [Finset.sum_cons]; exact (Lp.coeFn_add _ _).trans (((h i).const_smul (c i)).coeFn_toLp.add ih)

theorem inner_toLp {a b : X → ℂ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) : inner ℂ hb.toLp ha.toLp = ∫ x, a x * star (b x) ∂ν :=
  integral_congr_ae (by filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x e e'; rw [e, e']; rfl)

theorem gram (hf : ∀ i, MemLp (f i) 2 ν) (hg : ∀ i, MemLp (g i) 2 μ) (h : ∀ i j, ∫ x, f i x * star (f j x) ∂ν = ∫ x, g i x * star (g j x) ∂μ) (s : Finset ι) (c : ι → ℂ) :
    eLpNorm (fun x => ∑ i ∈ s, c i * f i x) 2 ν = eLpNorm (fun x => ∑ i ∈ s, c i * g i x) 2 μ := by
  rw [← enorm_sum hf, ← enorm_sum hg, enorm_eq_iff_norm_eq, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, inner_toLp, h]

theorem riesz {E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (a : E →ₗ[ℂ] H) (l : E →ₗ[ℂ] ℂ) (C : ℝ≥0)
    (h : ∀ p, ‖l p‖ ≤ C * ‖a p‖) : ∃ e : H, ‖e‖ ≤ C ∧ ∀ p, inner ℂ e (a p) = l p := by
  obtain ⟨s, hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  have e (x) : a (s x) = x := congrArg Subtype.val (LinearMap.congr_fun hs x)
  obtain ⟨L, hL, n⟩ := exists_extension_norm_eq a.range ((l ∘ₗ s).mkContinuous C fun x => (h (s x)).trans (by rw [e]; rfl))
  refine ⟨(InnerProductSpace.toDual ℂ H).symm L, by rw [LinearIsometryEquiv.norm_map, n]; exact LinearMap.mkContinuous_norm_le _ C.2 _, fun p => ?_⟩
  refine InnerProductSpace.toDual_symm_apply.trans ((hL (a.rangeRestrict p)).trans ?_)
  show l (s _) = _
  simpa [e, sub_eq_zero] using h (s (a.rangeRestrict p) - p)

theorem exists_measure (hf : ∀ i, MemLp (f i) 2 ν) (z : ι → ℂ) (C : ℝ≥0)
    (h : ∀ (s : Finset ι) (c : ι → ℂ) (B : ℝ), 0 ≤ B → eLpNorm (fun x => ∑ i ∈ s, c i * f i x) 2 ν ≤ .ofReal B → ‖∑ i ∈ s, c i * z i‖ ≤ C * B) :
    ∃ (ν' : Measure X) (d : X → ℂ), ν' ≪ ν ∧ ν' .univ ≤ C * ν .univ ^ (2⁻¹ : ℝ) ∧ Measurable d ∧ (∀ x, ‖d x‖ ≤ 1) ∧ ∀ i, Integrable (f i) ν' ∧ ∫ x, f i x * d x ∂ν' = z i := by
  obtain ⟨e, n, he⟩ := riesz (Finsupp.linearCombination ℂ fun i => (hf i).toLp) (Finsupp.linearCombination ℂ z) C fun p =>
    h p.support p _ (norm_nonneg _) (by rw [ofReal_norm]; exact (enorm_sum hf p.support p).ge)
  have m := (Lp.stronglyMeasurable e).measurable
  refine ⟨ν.withDensity fun x => ‖e x‖₊, fun x => conj (e x) / ‖e x‖, withDensity_absolutelyContinuous .., ?_, by fun_prop, fun x => by simp [div_self_le_one], fun i => ⟨?_, ?_⟩⟩
  · have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (Lp.memLp e).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm (Lp.memLp e).aestronglyMeasurable, ← Lp.enorm_def] at this
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact this.trans (mul_le_mul' (enorm_le_coe.2 n) (by norm_num))
  · exact (integrable_withDensity_iff_integrable_smul m.nnnorm).2 (((Lp.memLp e).norm.ofReal (K := ℂ)).integrable_mul (hf i))
  · have := he (.single i 1)
    simp only [Finsupp.linearCombination_single, one_smul] at this
    rw [integral_withDensity_eq_integral_smul m.nnnorm, ← this]
    refine integral_congr_ae ((hf i).coeFn_toLp.mono fun x k => ?_)
    simp only [k, NNReal.smul_def, coe_nnnorm, Complex.real_smul, RCLike.inner_apply]
    rw [mul_left_comm, mul_div_cancel_of_imp' (by simp)]

theorem memLp_sum [Fintype ι] {ν : ι → Measure X} {a : X → ℂ} (h : ∀ i, MemLp a 2 (ν i)) : MemLp a 2 (.sum ν) := by
  rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_sum_measure_iff.2 fun i => (h i).aestronglyMeasurable), Measure.sum_fintype]
  exact integrable_finset_sum_measure.2 fun i _ => (memLp_two_iff_integrable_sq_norm (h i).aestronglyMeasurable).1 (h i)

theorem unique [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {d d' : X → ℂ}
    (m : Measurable d) (m' : Measurable d') (b : ∀ x, ‖d x‖ ≤ 1) (b' : ∀ x, ‖d' x‖ ≤ 1) {K : Set X} (cK : IsCompact K) (ae : ∀ᵐ x ∂(ν + ν'), x ∈ K)
    (A : Subalgebra ℝ C(X, ℝ)) (sep : A.SeparatesPoints) (h : ∀ a ∈ A, ∫ x, a x * d x ∂ν = ∫ x, a x * d' x ∂ν') {F : X → ℂ} (hF : Integrable F (ν + ν')) :
    ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν' := by
  have J {μ : Measure X} {d F : X → ℂ} (m : Measurable d) (b : ∀ x, ‖d x‖ ≤ 1) (i : Integrable F μ) : Integrable (fun x => F x * d x) μ :=
    i.mul_bdd m.aestronglyMeasurable (.of_forall b)
  have D {μ : Measure X} {d F G : X → ℂ} (m : Measurable d) (b : ∀ x, ‖d x‖ ≤ 1) (i : Integrable F μ) (j : Integrable G μ) :
      dist (∫ x, F x * d x ∂μ) (∫ x, G x * d x ∂μ) ≤ ∫ x, ‖F x - G x‖ ∂μ := by
    rw [dist_eq_norm, ← integral_sub (J m b i) (J m b j)]
    exact norm_integral_le_of_norm_le (i.sub j).norm (.of_forall fun x => by rw [← sub_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (b x))
  have lim {F G : X → ℂ} (i : Integrable F (ν + ν')) (j : Integrable G (ν + ν')) (e : ∫ x, G x * d x ∂ν = ∫ x, G x * d' x ∂ν') :
      dist (∫ x, F x * d x ∂ν) (∫ x, F x * d' x ∂ν') ≤ ∫ x, ‖F x - G x‖ ∂(ν + ν') := by
    have k : Integrable (fun x => ‖F x - G x‖) _ := (i.sub j).norm
    rw [integral_add_measure k.left_of_add_measure k.right_of_add_measure]
    exact (dist_triangle_right _ _ _).trans (add_le_add (D m b i.left_of_add_measure j.left_of_add_measure) (by rw [e]; exact D m' b' i.right_of_add_measure j.right_of_add_measure))
  have I (a : C(X, ℝ)) : Integrable (fun x => (a x : ℂ)) (ν + ν') := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae]; exact (Complex.continuous_ofReal.comp a.2).continuousOn.integrableOn_compact cK
  have R (c : C(X, ℝ)) : ∫ x, c x * d x ∂ν = ∫ x, c x * d' x ∂ν' := eq_of_forall_dist_le fun ε e => by
    obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt e ((ν + ν').real .univ)
    obtain ⟨a, k, n⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints sep c cK δ0
    refine (lim (I c) (I a) (h a k)).trans ((integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const δ) (ae.mono fun x k => ?_)).trans ((integral_const δ).trans_le l.le))
    simpa only [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev] using (n x k).le
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨G, l, j⟩ := hF.exists_boundedContinuous_integral_sub_le e
  obtain ⟨a, c, e⟩ : ∃ a c : C(X, ℝ), ∀ x, G x = a x + .I * c x := ⟨⟨fun x => (G x).re, by fun_prop⟩, ⟨fun x => (G x).im, by fun_prop⟩, by simp [Complex.ext_iff]⟩
  refine (lim hF j ?_).trans l
  simp only [e, add_mul, mul_assoc]
  rw [integral_add (J m b (I a).left_of_add_measure) ((J m b (I c).left_of_add_measure).const_mul _),
    integral_add (J m' b' (I a).right_of_add_measure) ((J m' b' (I c).right_of_add_measure).const_mul _)]
  simp only [integral_const_mul, R]

end ArtinSoluble.X.Fr.WhittakerMeasure
