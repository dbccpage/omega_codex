import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
open Set Filter Topology MeasureTheory MeasureTheory.Measure BoundedContinuousFunction
open scoped BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
theorem finiteDimensional_span_biTranslates {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ a, ∀ f ∈ W, (fun x => f (a * x)) ∈ W) {f} (hf : f ∈ W) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun p : K × K => fun k => f (p.1 * k * p.2))) := by
  let b := Module.finBasis ℂ W
  let m := fun (ij : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W)) (k : K) =>
    b.repr ⟨_, hW k _ (b ij.2).2⟩ ij.1
  have := FiniteDimensional.span_of_finite ℂ (finite_range m)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (range m)) (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨a, x⟩, rfl⟩
  have ev : ∀ (g : W) y, g.1 y = ∑ i, b.repr g i * (b i).1 y := fun g y => by
    have := congrArg (fun w : W => w.1 y) (b.sum_repr g)
    simpa [Finset.sum_apply, -Module.Basis.sum_repr] using this.symm
  have : (fun k => f (a * k * x)) = ∑ j, ∑ i, (b.repr ⟨_, hW a f hf⟩ j * (b i).1 x) • m (i, j) := by
    funext k
    have h := ev ⟨_, hW a f hf⟩ (k * x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc a]
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (b j).1 (k * x) = _ from ev ⟨_, hW k _ (b j).2⟩ x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [m]; ring
  change (fun k => f (a * k * x)) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] (φ : C(K, ℝ))
def convolutionKernelBounded (x : K) : K →ᵇ ℂ := mkOfCompact ⟨fun y => (φ (x⁻¹ * y) : ℂ), by fun_prop⟩
theorem continuous_convolutionKernelBounded : Continuous (convolutionKernelBounded φ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact K ℂ).continuous.comp
    (ContinuousMap.curry (⟨fun p : K × K => (φ (p.1⁻¹ * p.2) : ℂ), by fun_prop⟩ : C(K × K, ℂ))).continuous
def convolutionKernelL2 (x : K) : Lp ℂ 2 μ := toLp 2 μ ℂ (convolutionKernelBounded φ x)
theorem continuous_convolutionKernelL2 : Continuous (convolutionKernelL2 μ φ) := (toLp 2 μ ℂ).continuous.comp (continuous_convolutionKernelBounded φ)
theorem exists_norm_convolutionKernelL2_le : ∃ C, ∀ x, ‖convolutionKernelL2 μ φ x‖ ≤ C :=
  let ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_convolutionKernelL2 μ φ).continuousOn
  ⟨C, fun x => h x trivial⟩
def opS : Lp ℂ 2 μ →L[ℂ] (K →ᵇ ℂ) := LinearMap.mkContinuousOfExistsBound
  { toFun := fun h => mkOfCompact ⟨fun x => inner ℂ (convolutionKernelL2 μ φ x) h, (continuous_convolutionKernelL2 μ φ).inner continuous_const⟩
    map_add' := fun a b => by ext x; simp [inner_add_right]
    map_smul' := fun c a => by ext x; simp [inner_smul_right] } (by
  obtain ⟨C, hC⟩ := exists_norm_convolutionKernelL2_le μ φ
  exact ⟨C, fun h => (norm_le (mul_nonneg ((norm_nonneg _).trans (hC 1)) (norm_nonneg _))).2 fun x =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))⟩)
theorem convolutionOp_apply (h x) : opS μ φ h x = inner ℂ (convolutionKernelL2 μ φ x) h := rfl
theorem convolutionOp_eq_integral (h x) : opS μ φ h x = ∫ y, (φ (x⁻¹ * y) : ℂ) * h y ∂μ := by
  rw [convolutionOp_apply, L2.inner_def]
  refine integral_congr_ae ((coeFn_toLp 2 μ ℂ (convolutionKernelBounded φ x)).mono fun y hy => ?_)
  simp only [convolutionKernelL2, hy, RCLike.inner_apply]
  simp [convolutionKernelBounded, mul_comm]
theorem convolutionOp_toLp (f : K →ᵇ ℂ) (x) : opS μ φ (toLp 2 μ ℂ f) x = ∫ y, (φ (x⁻¹ * y) : ℂ) * f y ∂μ := by
  rw [convolutionOp_eq_integral]
  exact integral_congr_ae ((coeFn_toLp 2 μ ℂ f).mono fun y hy => by simp only [hy])
theorem isCompactOperator_convolutionOp : IsCompactOperator (opS μ φ) := by
  obtain ⟨C, hC⟩ := exists_norm_convolutionKernelL2_le μ φ
  refine (isCompactOperator_iff_isCompact_closure_image_ball (opS μ φ).toLinearMap one_pos).2
    (arzela_ascoli (Metric.closedBall 0 C) (isCompact_closedBall _ _) _ ?_ fun x => ?_)
  · rintro _ x ⟨h, hh, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (mem_ball_zero_iff.1 hh).le).trans (hC x))
  · rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 ((continuous_convolutionKernelL2 μ φ).tendsto x) ε hε] with y hy
    rintro ⟨_, h, hh, rfl⟩
    change dist (inner ℂ (convolutionKernelL2 μ φ x) h) (inner ℂ (convolutionKernelL2 μ φ y) h) < ε
    rw [dist_eq_norm, ← inner_sub_left]
    rw [dist_comm, dist_eq_norm] at hy
    exact ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (mem_ball_zero_iff.1 hh).le)).trans_lt hy
theorem isSymmetric_toLp_comp_convolutionOp (hs : ∀ x, φ x⁻¹ = φ x) : ((toLp 2 μ ℂ).comp (opS μ φ)).toLinearMap.IsSymmetric := by
  intro h g
  have ig : Integrable (fun x => g x • convolutionKernelBounded φ x) μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_convolutionKernelBounded φ).continuousOn
    exact ((Lp.memLp g).integrable one_le_two).smul_of_top_left
      (memLp_top_of_bound (continuous_convolutionKernelBounded φ).aestronglyMeasurable_of_compactSpace C (ae_of_all _ fun x => hC x trivial))
  have e : opS μ φ g = ∫ x, g x • convolutionKernelBounded φ x ∂μ := by
    ext y
    rw [convolutionOp_eq_integral]
    have := (evalCLM ℂ y).integral_comp_comm ig
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) this
    simp [convolutionKernelBounded, ← hs (x⁻¹ * y), mul_comm]
  change inner ℂ (toLp 2 μ ℂ (opS μ φ h)) g = inner ℂ h (toLp 2 μ ℂ (opS μ φ g))
  rw [e, ← (toLp 2 μ ℂ).integral_comp_comm ig, ← integral_inner ((toLp 2 μ ℂ).integrable_comp ig), L2.inner_def]
  refine integral_congr_ae ((coeFn_toLp 2 μ ℂ (opS μ φ h)).mono fun y hy => ?_)
  simp only [hy, RCLike.inner_apply, map_smul, inner_smul_right, convolutionOp_apply, inner_conj_symm]
  rfl
theorem convolutionOp_approx_by_finite_functions (hs : ∀ x, φ x⁻¹ = φ x) (h : Lp ℂ 2 μ) {ε : ℝ} (hε : 0 < ε) : ∃ f : K →ᵇ ℂ, ‖opS μ φ h - f‖ < ε ∧
    ∃ W : Submodule ℂ (K → ℂ), FiniteDimensional ℂ W ∧ (∀ a, ∀ f ∈ W, (fun x => f (a * x)) ∈ W) ∧ ⇑f ∈ W := by
  let T := (toLp 2 μ ℂ).comp (opS μ φ)
  have cT : IsCompactOperator T := (isCompactOperator_convolutionOp μ φ).clm_comp (toLp 2 μ ℂ)
  have d := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot cT (isSymmetric_toLp_comp_convolutionOp μ φ hs)
  rw [← Submodule.topologicalClosure_eq_top_iff] at d
  have hd : h ∈ closure ((⨆ c, Module.End.eigenspace T.toLinearMap c : Submodule ℂ _) : Set _) :=
    (d ▸ Submodule.mem_top : h ∈ Submodule.topologicalClosure _)
  obtain ⟨h', a, b⟩ := mem_closure_iff_nhds.1 hd _ ((opS μ φ).continuous.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hε))
  refine ⟨opS μ φ h', by rw [← dist_eq_norm, dist_comm]; exact a, ?_⟩
  refine Submodule.iSup_induction _ (motive := fun h' => ∃ W : Submodule ℂ (K → ℂ), FiniteDimensional ℂ W ∧
    (∀ a, ∀ f ∈ W, (fun x => f (a * x)) ∈ W) ∧ ⇑(opS μ φ h') ∈ W) b (fun c x hx => ?_)
    ⟨⊥, inferInstance, fun a f hf => by rw [(Submodule.mem_bot ℂ).1 hf]; rfl, by simp⟩ ?_
  · have hx : toLp 2 μ ℂ (opS μ φ x) = c • x := Module.End.mem_eigenspace_iff.1 hx
    by_cases c0 : c = 0
    · have : opS μ φ x = 0 := toLp_injective μ (𝕜 := ℂ) (p := 2) (by rw [hx, c0]; simp)
      exact ⟨⊥, inferInstance, fun a f hf => by rw [(Submodule.mem_bot ℂ).1 hf]; rfl, by simp [this]⟩
    have := ContinuousLinearMap.finite_dimensional_eigenspace cT c c0
    let co : (K →ᵇ ℂ) →ₗ[ℂ] (K → ℂ) := ⟨⟨DFunLike.coe, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine ⟨(Module.End.eigenspace T.toLinearMap c).map (co.comp (opS μ φ).toLinearMap), inferInstance, ?_,
      x, Module.End.mem_eigenspace_iff.2 hx, rfl⟩
    rintro a _ ⟨y, hy, rfl⟩
    have hy : toLp 2 μ ℂ (opS μ φ y) = c • y := Module.End.mem_eigenspace_iff.1 hy
    let g : K →ᵇ ℂ := (opS μ φ y).compContinuous ⟨(a * ·), by fun_prop⟩
    have e : opS μ φ (toLp 2 μ ℂ g) = c • g := by
      ext z
      have h1 := convolutionOp_toLp μ φ (opS μ φ y) (a * z)
      rw [hy, map_smul, ← integral_mul_left_eq_self _ a] at h1
      rw [convolutionOp_toLp]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) h1.symm
      simp [g, mul_assoc]
    refine ⟨c⁻¹ • toLp 2 μ ℂ g, Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.2 ?_), ?_⟩
    · change toLp 2 μ ℂ (opS μ φ _) = _
      rw [e, map_smul]
    · change ⇑(opS μ φ (c⁻¹ • _)) = _
      rw [map_smul, e, inv_smul_smul₀ c0]; rfl
  · rintro x y ⟨W, a1, a2, a3⟩ ⟨W', b1, b2, b3⟩
    refine ⟨W ⊔ W', inferInstance, fun a f hf => ?_, by rw [map_add]; exact Submodule.add_mem_sup a3 b3⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hf
    exact Submodule.add_mem_sup (a2 a p hp) (b2 a q hq)
end
theorem peterWeylDensity_holds : PeterWeylDensity := by
  intro K _ _ _ _ _ f hf e he
  borelize K
  let μ : Measure K := haar
  have uc : ∀ᶠ v in 𝓝 (1 : K), ∀ x ∈ univ, ‖f (x * v) - f x‖ < e / 2 :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (Continuous.tendsto' (f := fun p : K × K => ‖f (p.2 * p.1) - f p.2‖) (by fun_prop) _ 0 (by simp)).eventually
        (gt_mem_nhds (half_pos he))
  obtain ⟨V, v1, v2, v3⟩ := mem_nhds_iff.1 uc
  obtain ⟨ψ, p1, p2, -, p3⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : K)))
    v2.isClosed_compl (disjoint_left.2 fun x hx h => h (hx ▸ v3))
  have c0 : Continuous fun x => ψ x * ψ x⁻¹ := by fun_prop
  have n0 : ∀ x, 0 ≤ ψ x * ψ x⁻¹ := fun x => mul_nonneg (p3 _).1 (p3 _).1
  have I0 : 0 < ∫ x, ψ x * ψ x⁻¹ ∂μ := c0.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) n0
    (x := 1) (by simp [show ψ 1 = 1 from p1 rfl])
  let φ : C(K, ℝ) := ⟨fun x => ψ x * ψ x⁻¹ / ∫ x, ψ x * ψ x⁻¹ ∂μ, c0.div_const _⟩
  have i1 : ∫ x, φ x ∂μ = 1 := (integral_div _ _).trans (div_self I0.ne')
  have n1 : ∀ x, 0 ≤ φ x := fun x => div_nonneg (n0 x) I0.le
  obtain ⟨f', a, W, b, c, d⟩ := convolutionOp_approx_by_finite_functions μ φ (fun x => by simp [φ, mul_comm])
    (toLp 2 μ ℂ (mkOfCompact ⟨f, hf⟩)) (half_pos he)
  refine ⟨f', f'.continuous, fun k => ?_, finiteDimensional_span_biTranslates W c d⟩
  have h1 := ((opS μ φ (toLp 2 μ ℂ (mkOfCompact ⟨f, hf⟩)) - f').norm_coe_le_norm k).trans_lt a
  have it : ∀ g : K → ℂ, Continuous g → Integrable g μ := fun g hg =>
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : ‖opS μ φ (toLp 2 μ ℂ (mkOfCompact ⟨f, hf⟩)) k - f k‖ ≤ e / 2 := by
    rw [convolutionOp_toLp, ← integral_mul_left_eq_self _ k]
    have : f k = ∫ x, (φ x : ℂ) * f k ∂μ := by rw [integral_mul_const, integral_complex_ofReal, i1]; simp
    simp only [inv_mul_cancel_left, mkOfCompact_apply, ContinuousMap.coe_mk]
    rw [this, ← integral_sub (it _ (by fun_prop)) (it _ (by fun_prop))]
    refine (norm_integral_le_of_norm_le (g := fun x => φ x * (e / 2)) ((φ.continuous.mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun x => ?_)).trans
      (by rw [integral_mul_const, i1, one_mul])
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (n1 x)]
    by_cases hx : x ∈ V
    · exact mul_le_mul_of_nonneg_left (v1 hx k trivial).le (n1 x)
    · simp [φ, show ψ x = 0 from p2 hx]
  rw [BoundedContinuousFunction.sub_apply] at h1
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (opS μ φ (toLp 2 μ ℂ (mkOfCompact ⟨f, hf⟩)) k) _
    _ < e / 2 + e / 2 := add_lt_add_of_le_of_lt (by rwa [norm_sub_rev]) h1
    _ = e := add_halves e
end WhittakerFunctionals
