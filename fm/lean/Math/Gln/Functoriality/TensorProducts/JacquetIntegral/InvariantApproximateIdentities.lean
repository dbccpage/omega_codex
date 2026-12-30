import Gln.Functoriality.TensorProducts.JacquetIntegral.Defs
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.InvariantApproximateIdentities
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open UnitaryWhittaker.SectionKernelFamily (LL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def q (M : ArchimedeanMatrixAlgebra₂ K m) : ℝ := (∑ w, ∑ i, ∑ j, ‖(M.1 w - 1) i j‖ ^ 2) + ∑ w, ∑ i, ∑ j, ‖(M.2 w - 1) i j‖ ^ 2

def eR (w : RP K) (i j : Fin m) : ArchimedeanMatrixAlgebra₂ K m →ₗ[ℝ] ℝ where
  toFun M := M.1 w i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def eC (w : CP K) (i j : Fin m) : ArchimedeanMatrixAlgebra₂ K m →ₗ[ℝ] ℂ where
  toFun M := M.2 w i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contDiff_sqDistToOne {n : WithTop ℕ∞} : ContDiff ℝ n (q (K := K) (m := m)) := by
  unfold q
  refine ContDiff.add (ContDiff.sum fun w _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
    (ContDiff.sum fun w _ => ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  · have h : ContDiff ℝ n fun M : ArchimedeanMatrixAlgebra₂ K m => eR w i j M - (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
      (LinearMap.toContinuousLinearMap (eR (K := K) w i j)).contDiff.sub contDiff_const
    exact (contDiff_norm_sq ℝ).comp h
  · have h : ContDiff ℝ n fun M : ArchimedeanMatrixAlgebra₂ K m => eC w i j M - (1 : Matrix (Fin m) (Fin m) ℂ) i j :=
      (LinearMap.toContinuousLinearMap (eC (K := K) w i j)).contDiff.sub contDiff_const
    exact (contDiff_norm_sq ℂ).comp h

theorem hs_tr {𝕜 : Type} [RCLike 𝕜] (A : Matrix (Fin m) (Fin m) 𝕜) :
    ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : 𝕜) = (Aᴴ * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul]
  push_cast
  exact Finset.sum_comm

theorem hs_conj {𝕜 : Type} [RCLike 𝕜] {u : GL (Fin m) 𝕜} (hu : u.valᴴ * u.val = 1) (X : Matrix (Fin m) (Fin m) 𝕜) :
    ∑ i, ∑ j, ‖((u⁻¹).val * X * u.val - 1) i j‖ ^ 2 = ∑ i, ∑ j, ‖(X - 1) i j‖ ^ 2 := by
  have hu' : u.val * u.valᴴ = 1 := mul_eq_one_comm.1 hu
  have hi : (u⁻¹).val = u.valᴴ := by
    have : (u⁻¹).val = u.valᴴ * u.val * (u⁻¹).val := by rw [hu, Matrix.one_mul]
    rw [this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e1 : (u⁻¹).val * X * u.val - 1 = u.valᴴ * (X - 1) * u.val := by
    rw [hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu]
  rw [e1]
  apply (RCLike.ofReal_injective (K := 𝕜))
  rw [hs_tr, hs_tr]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc u.val u.valᴴ, hu', Matrix.one_mul, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hu', Matrix.mul_one]

theorem conjTranspose_mul_self_of_mem_maximalCompact {κ : ArchimedeanGL₃ K m} (h : κ ∈ ArchimedeanMaximalCompactGL K m) : (∀ w, (κ.1 w).valᴴ * (κ.1 w).val = 1) ∧ ∀ w, (κ.2 w).valᴴ * (κ.2 w).val = 1 := by
  rw [Subgroup.mem_prod, Subgroup.mem_pi, Subgroup.mem_pi] at h
  exact ⟨fun w => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (h.1 w (mem_univ _)), fun w => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (h.2 w (mem_univ _))⟩

theorem q_inv {κ : ArchimedeanGL₃ K m} (h : κ ∈ ArchimedeanMaximalCompactGL K m) (M : ArchimedeanMatrixAlgebra₂ K m) : q (rI κ⁻¹ * M * rI κ) = q M := by
  obtain ⟨h1, h2⟩ := conjTranspose_mul_self_of_mem_maximalCompact h
  unfold q
  congr 1
  · exact Finset.sum_congr rfl fun w _ => hs_conj (h1 w) (M.1 w)
  · exact Finset.sum_congr rfl fun w _ => hs_conj (h2 w) (M.2 w)

theorem q_one : q (rI (1 : ArchimedeanGL₃ K m)) = 0 := by
  rw [map_one]; simp [q]

theorem q_nn (M : ArchimedeanMatrixAlgebra₂ K m) : 0 ≤ q M := by
  unfold q
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mat_le' {𝕜 : Type} [NormedField 𝕜] (M : Matrix (Fin m) (Fin m) 𝕜) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M‖ ≤ m * B := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ (⟨m * B, by positivity⟩ : NNReal) := Finset.sup_le fun i _ => by
    refine NNReal.coe_le_coe.1 ?_
    simp only [NNReal.coe_sum, coe_nnnorm]
    calc ∑ j, ‖M i j‖ ≤ ∑ j : Fin m, B := Finset.sum_le_sum fun j _ => h i j
      _ = m * B := by simp
  exact NNReal.coe_le_coe.2 this

theorem norm_real_entry_sq_le_sqDistToOne (M : ArchimedeanMatrixAlgebra₂ K m) (w i j) : ‖(M.1 w - 1) i j‖ ^ 2 ≤ q M := by
  unfold q
  have h1 := Finset.single_le_sum (f := fun j => ‖(M.1 w - 1) i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖(M.1 w - 1) i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := Finset.single_le_sum (f := fun w => ∑ i, ∑ j, ‖(M.1 w - 1) i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ w)
  have h4 : 0 ≤ ∑ w, ∑ i, ∑ j, ‖(M.2 w - 1) i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith
theorem norm_complex_entry_sq_le_sqDistToOne (M : ArchimedeanMatrixAlgebra₂ K m) (w i j) : ‖(M.2 w - 1) i j‖ ^ 2 ≤ q M := by
  unfold q
  have h1 := Finset.single_le_sum (f := fun j => ‖(M.2 w - 1) i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, ‖(M.2 w - 1) i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := Finset.single_le_sum (f := fun w => ∑ i, ∑ j, ‖(M.2 w - 1) i j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ w)
  have h4 : 0 ≤ ∑ w, ∑ i, ∑ j, ‖(M.1 w - 1) i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem q_small {t : ℝ} (t0 : 0 < t) {M : ArchimedeanMatrixAlgebra₂ K m} (h : q M < t ^ 2) : ‖M - 1‖ ≤ m * t := by
  have e : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ q M → x ≤ t := fun x x0 hx => by
    by_contra c; push Not at c; nlinarith
  have mt : 0 ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) t0.le
  refine (Prod.norm_def _).le.trans (max_le ((pi_norm_le_iff_of_nonneg mt).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg mt).2 fun w => ?_))
  · have h1 : (M - 1).1 w = M.1 w - 1 := rfl
    rw [h1]; exact mat_le' _ t0.le fun i j => e _ (norm_nonneg _) (norm_real_entry_sq_le_sqDistToOne M w i j)
  · have h1 : (M - 1).2 w = M.2 w - 1 := rfl
    rw [h1]; exact mat_le' _ t0.le fun i j => e _ (norm_nonneg _) (norm_complex_entry_sq_le_sqDistToOne M w i j)

theorem bump (ν : Measure (ArchimedeanGL₃ K m)) [ν.IsHaarMeasure] {U : Set (ArchimedeanGL₃ K m)} (hU : U ∈ 𝓝 (1 : ArchimedeanGL₃ K m)) :
    ∃ b : ArchimedeanMatrixAlgebra₂ K m → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ (∀ M, 0 ≤ b M) ∧ (∀ κ ∈ ArchimedeanMaximalCompactGL K m, ∀ M, b (rI κ⁻¹ * M * rI κ) = b M) ∧
      HasCompactSupport (fun g : ArchimedeanGL₃ K m => b (rI g)) ∧ ∫ g, b (rI g) ∂ν = 1 ∧ ∀ g, b (rI g) ≠ 0 → g ∈ U := by
  obtain ⟨K₀, k1, k2⟩ := exists_compact_mem_nhds (1 : ArchimedeanGL₃ K m)
  obtain ⟨V, hV, s⟩ := mem_comap.1 ((LL K m).emb.isInducing.nhds_eq_comap 1 ▸ inter_mem hU k2)
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ρ / (2 * (m + 1)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have mt : (m : ℝ) * t < ρ := by
    rw [ht, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  let β : ContDiffBump (0 : ℝ) := ⟨t ^ 2 / 2, t ^ 2, by positivity, by nlinarith⟩
  have key : ∀ g : ArchimedeanGL₃ K m, β (q (rI g)) ≠ 0 → g ∈ U ∩ K₀ := fun g hg => by
    have h1 : q (rI g) ∈ Metric.ball (0 : ℝ) (t ^ 2) := by rw [← β.support_eq]; exact hg
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (q_nn _)] at h1
    refine s (hρ ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    have : (LL K m).r 1 = 1 := map_one _
    rw [this]
    exact lt_of_le_of_lt (q_small t0 h1) mt
  have bc : Continuous fun g : ArchimedeanGL₃ K m => β (q (rI g)) :=
    β.continuous.comp ((contDiff_sqDistToOne (n := 0)).continuous.comp (LL K m).emb.continuous)
  have bs : HasCompactSupport fun g : ArchimedeanGL₃ K m => β (q (rI g)) := HasCompactSupport.intro k1 fun g hg => by
    by_contra e; exact hg (key g e).2
  have b1 : β (q (rI (1 : ArchimedeanGL₃ K m))) = 1 := by
    rw [q_one]; exact β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  have p : 0 < ∫ g, β (q (rI g)) ∂ν := bc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) bs
    (fun _ => β.nonneg) (by rw [b1]; exact one_ne_zero)
  refine ⟨fun M => (∫ g, β (q (rI g)) ∂ν)⁻¹ * β (q M), contDiff_const.mul (β.contDiff.comp contDiff_sqDistToOne),
    fun M => mul_nonneg (inv_pos.2 p).le β.nonneg, fun κ hκ M => by simp only [q_inv hκ],
    bs.mul_left, by rw [integral_const_mul, inv_mul_cancel₀ p.ne'], fun g hg => (key g (right_ne_zero_of_mul hg)).1⟩

theorem invariantApproximateIdentitiesExist_proof : InvariantApproximateIdentitiesExist := by
  intro K _ _ m ν hν I _ f δ hf hδ
  have := hν
  have hU : {g : ArchimedeanGL₃ K m | ∀ i, ‖f i g - f i 1‖ ≤ δ} ∈ 𝓝 (1 : ArchimedeanGL₃ K m) := eventually_all.2 fun i =>
    (((hf i).sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const hδ
  obtain ⟨b, bd, b0, bi, bs, b1, bU⟩ := bump ν hU
  have bc : Continuous fun g : ArchimedeanGL₃ K m => b (rI g) := bd.continuous.comp (LL K m).emb.continuous
  have ac : Continuous fun g : ArchimedeanGL₃ K m => ((b (rI g) : ℝ) : ℂ) := Complex.continuous_ofReal.comp bc
  have asupp : HasCompactSupport fun g : ArchimedeanGL₃ K m => ((b (rI g) : ℝ) : ℂ) := bs.comp_left (g := Complex.ofReal) rfl
  have aint : ∫ g, ((b (rI g) : ℝ) : ℂ) ∂ν = 1 := by rw [integral_complex_ofReal, b1]; simp
  refine ⟨fun M => ((b M : ℝ) : ℂ), ⟨Complex.ofRealCLM.contDiff.comp bd, asupp⟩,
    fun κ hκ M => by simp only [bi κ hκ], fun i => ?_⟩
  have I1 : Integrable (fun x => ((b (rI x) : ℝ) : ℂ) * f i x) ν :=
    (ac.mul (hf i)).integrable_of_hasCompactSupport asupp.mul_right
  have I2 : Integrable (fun x => ((b (rI x) : ℝ) : ℂ) * f i 1) ν :=
    (ac.mul continuous_const).integrable_of_hasCompactSupport asupp.mul_right
  have e1 : RightConvolutionAction₂ ν (fun M => ((b M : ℝ) : ℂ)) (f i) 1 - f i 1 = ∫ x, ((b (rI x) : ℝ) : ℂ) * (f i x - f i 1) ∂ν := by
    simp only [RightConvolutionAction₂, RightConvolution₃, one_mul, mul_sub]
    rw [integral_sub I1 I2, integral_mul_const, aint, one_mul]
  rw [e1]
  have ib : Integrable (fun x => b (rI x) * δ) ν :=
    (bc.mul continuous_const).integrable_of_hasCompactSupport bs.mul_right
  refine (norm_integral_le_of_norm_le ib (.of_forall fun x => ?_)).trans_eq ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b0 _)]
    by_cases e : b (rI x) = 0
    · rw [e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (bU x e i) (b0 _)
  · rw [integral_mul_const, b1, one_mul]

section tup
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : Par K m}

theorem iwasawa_decomposition_infinite (g : ArchimedeanGL₃ K m) : ∃ (b : ArchimedeanGL₃ K m) (κ : ArchimedeanMaximalCompact K m), InArchimedeanBorel b ∧ g = b * kI κ := by
  choose b₁ k₁ hk₁ hb₁ e₁ using fun w => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (g.1 w)
  choose b₂ k₂ hk₂ hb₂ e₂ using fun w => AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ (g.2 w)
  exact ⟨(b₁, b₂), (fun w => ⟨k₁ w, hk₁ w⟩, fun w => ⟨k₂ w, hk₂ w⟩), ⟨hb₁, hb₂⟩, Prod.ext (funext e₁) (funext e₂)⟩

theorem compactInclusion_mem_maximalCompact (κ : ArchimedeanMaximalCompact K m) : kI κ ∈ ArchimedeanMaximalCompactGL K m :=
  Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun w _ => (κ.1 w).2, (Subgroup.mem_pi _).2 fun w _ => (κ.2 w).2⟩

theorem cont_blk {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) (w : RP K) {i j : Fin m} (hj : j.val = i.val + 1)
    {r : ℝ → GL (Fin m) ℝ} (hr : ∀ θ, IsRot i j θ (r θ)) (p : ℤ) (g : ArchimedeanGL₃ K m) :
    Continuous fun θ : ℝ => f ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) := by
  have hij : i ≠ j := fun e => by rw [e] at hj; omega
  exact (hf.comp (((UnitaryWhittaker.SectionKernelFamily.continuous_jR₂ w).comp (UnitaryWhittaker.SectionKernelFamily.r_cont hij hr)).mul continuous_const)).mul (by fun_prop)

theorem blockSection_zero : IsBlockSection e l k c (0 : ArchimedeanGL₃ K m → ℂ) :=
  ⟨⟨continuous_const, fun b g hb => by simp⟩, fun w i j hi hj r hr p g hp => by simp⟩

theorem blockSection_add {f f' : ArchimedeanGL₃ K m → ℂ} (h : IsBlockSection e l k c f) (h' : IsBlockSection e l k c f') : IsBlockSection e l k c (f + f') := by
  refine ⟨⟨h.1.1.add h'.1.1, fun b g hb => by simp only [Pi.add_apply, h.1.2 b g hb, h'.1.2 b g hb, mul_add]⟩,
    fun w i j hi hj r hr p g hp => ?_⟩
  have e1 : ∀ θ : ℝ, (f + f') ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) =
      f ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) + f' ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) :=
    fun θ => by simp only [Pi.add_apply, add_mul]
  simp only [e1]
  rw [intervalIntegral.integral_add ((cont_blk h.1.1 w hj hr p g).intervalIntegrable _ _)
    ((cont_blk h'.1.1 w hj hr p g).intervalIntegrable _ _), h.2 w i j hi hj r hr p g hp, h'.2 w i j hi hj r hr p g hp, add_zero]

theorem blockSection_smul (a : ℂ) {f : ArchimedeanGL₃ K m → ℂ} (h : IsBlockSection e l k c f) : IsBlockSection e l k c (a • f) := by
  refine ⟨⟨continuous_const.mul h.1.1, fun b g hb => by simp only [Pi.smul_apply, smul_eq_mul, h.1.2 b g hb]; ring⟩,
    fun w i j hi hj r hr p g hp => ?_⟩
  have e1 : ∀ θ : ℝ, (a • f) ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) =
      a * (f ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I))) := fun θ => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [e1]
  rw [intervalIntegral.integral_const_mul, h.2 w i j hi hj r hr p g hp, mul_zero]

theorem inducedSection_rt {f : ArchimedeanGL₃ K m → ℂ} (h : IsBlockSection e l k c f) (x : ArchimedeanGL₃ K m) : IsBlockSection e l k c (SymplecticTransfer.rt x f) :=
  ⟨UnitaryWhittaker.SectionKernelFamily.sect_rt' h.1 x, UnitaryWhittaker.SectionKernelFamily.blk_right_translate h.2 x⟩

def SBs (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ) (c : Par K m) : Submodule ℂ (ArchimedeanGL₃ K m → ℂ) where
  carrier := {f | IsBlockSection e l k c f}
  add_mem' := blockSection_add
  zero_mem' := blockSection_zero
  smul_mem' := blockSection_smul

theorem kf_law {ι : Type} [Fintype ι] {M : ArchimedeanGL₃ K m → ι → ι → ℂ} {h : ι → ArchimedeanGL₃ K m → ℂ} (hl : Law M h) (i : ι) : IsMaximalCompactFinite (h i) := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range h)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range h)) (Submodule.span_le.2 ?_)
  rintro _ ⟨κ, hκ, rfl⟩
  have : SymplecticTransfer.rt κ (h i) = ∑ j, M κ i j • h j := funext fun g => by
    simp only [SymplecticTransfer.rt, hl κ hκ i g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  show SymplecticTransfer.rt κ (h i) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def SectionTuplesWithLaw (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (k : RP K → Fin m → ℕ) (c : Par K m) {ι : Type} [Fintype ι]
    (M : ArchimedeanGL₃ K m → ι → ι → ℂ) : Submodule ℂ (ι → ArchimedeanGL₃ K m → ℂ) where
  carrier := {h | Law M h ∧ ∀ i, IsBlockSection e l k c (h i)}
  add_mem' := fun {h h'} a b => ⟨fun κ hκ i g => by
      simp only [Pi.add_apply, a.1 κ hκ i g, b.1 κ hκ i g, mul_add, Finset.sum_add_distrib],
    fun i => blockSection_add (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨fun κ hκ i g => by simp, fun i => blockSection_zero⟩
  smul_mem' := fun x h a => ⟨fun κ hκ i g => by
      simp only [Pi.smul_apply, smul_eq_mul, a.1 κ hκ i g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring,
    fun i => blockSection_smul x (a.2 i)⟩

def ev {ι : Type} [Fintype ι] (M : ArchimedeanGL₃ K m → ι → ι → ℂ) : SectionTuplesWithLaw e l k c M →ₗ[ℂ] (ι → ℂ) where
  toFun h := fun i => h.1 i 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_inj {ι : Type} [Fintype ι] (M : ArchimedeanGL₃ K m → ι → ι → ℂ) : Function.Injective (ev (e := e) (l := l) (k := k) (c := c) M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h h0
  have z : ∀ i, h.1 i 1 = 0 := fun i => congrFun h0 i
  refine Subtype.ext (funext fun i => funext fun g => ?_)
  obtain ⟨b, κ, hb, rfl⟩ := iwasawa_decomposition_infinite g
  have e1 := h.2.1 (kI κ) (compactInclusion_mem_maximalCompact κ) i 1
  rw [one_mul] at e1
  show h.1 i (b * kI κ) = 0
  rw [(h.2.2 i).1.2 b (kI κ) hb, e1]
  simp [z]

theorem exists_basis_section_tuples {ι : Type} [Fintype ι] (M : ArchimedeanGL₃ K m → ι → ι → ℂ) : ∃ (s : ℕ) (η : Fin s → ι → ArchimedeanGL₃ K m → ℂ) (p : Fin s → (ι → ℂ) →L[ℂ] ℂ),
    (∀ j, Law M (η j) ∧ ∀ i, IsKFiniteBlockSection e l k c (η j i)) ∧ (∀ j j', p j (fun i => η j' i 1) = if j = j' then 1 else 0) ∧
    ∀ h, Law M h → (∀ i, IsBlockSection e l k c (h i)) → ∀ i g, h i g = ∑ j, p j (fun i => h i 1) * η j i g := by
  haveI : FiniteDimensional ℂ (SectionTuplesWithLaw e l k c M) := FiniteDimensional.of_injective _ (ev_inj M)
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (ev (e := e) (l := l) (k := k) (c := c) M)
    (LinearMap.ker_eq_bot.2 (ev_inj M))
  let bH := Module.finBasis ℂ (SectionTuplesWithLaw e l k c M)
  have hp : ∀ x : SectionTuplesWithLaw e l k c M, G (ev M x) = x := fun x => by
    have := congrArg (fun T => T x) hG; simpa using this
  refine ⟨_, fun j => (bH j).1, fun j => LinearMap.toContinuousLinearMap ((bH.coord j).comp G),
    fun j => ⟨(bH j).2.1, fun i => ⟨(bH j).2.2 i, kf_law (bH j).2.1 i⟩⟩, fun j j' => ?_, fun h hl hs i g => ?_⟩
  · have : (fun i => (bH j').1 i 1) = ev M (bH j') := rfl
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply, this, hp,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hj : j = j' <;> simp [hj]
  · have hH : h ∈ SectionTuplesWithLaw e l k c M := ⟨hl, hs⟩
    have e0 := congrArg Subtype.val (bH.sum_repr ⟨h, hH⟩)
    have e1 : h i g = (∑ j, bH.repr ⟨h, hH⟩ j • (bH j).1) i g := by
      rw [Submodule.coe_sum] at e0; simp only [Submodule.coe_smul] at e0; rw [e0]
    rw [e1, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (fun i => h i 1) = ev M ⟨h, hH⟩ := rfl
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      this, hp, Module.Basis.coord_apply]

theorem rightTranslate_rightTranslate₁₁ (κ κ' : ArchimedeanGL₃ K m) (f : ArchimedeanGL₃ K m → ℂ) : SymplecticTransfer.rt κ (SymplecticTransfer.rt κ' f) = SymplecticTransfer.rt (κ * κ') f := by
  funext g; simp only [SymplecticTransfer.rt, mul_assoc]

theorem exists_section_tuple_combination {f : ArchimedeanGL₃ K m → ℂ} (hf : IsKFiniteBlockSection e l k c f) : ∃ (s : ℕ) (M : ArchimedeanGL₃ K m → Fin s → Fin s → ℂ) (h : Fin s → ArchimedeanGL₃ K m → ℂ) (x : Fin s → ℂ),
    Law M h ∧ (∀ i, IsKFiniteBlockSection e l k c (h i)) ∧ ∀ g, f g = ∑ i, x i * h i g := by
  set U := Submodule.span ℂ ((fun κ => SymplecticTransfer.rt κ f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m))) with hU
  haveI : FiniteDimensional ℂ U := hf.2
  have rtU : ∀ κ ∈ ArchimedeanMaximalCompactGL K m, ∀ u ∈ U, SymplecticTransfer.rt κ u ∈ U := fun κ hκ u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨κ', hκ', rfl⟩ := hx
      rw [rightTranslate_rightTranslate₁₁]; exact Submodule.subset_span ⟨_, mul_mem hκ hκ', rfl⟩
    | zero => exact (show SymplecticTransfer.rt κ (0 : ArchimedeanGL₃ K m → ℂ) = 0 from rfl) ▸ U.zero_mem
    | add x y _ _ a b => exact (show SymplecticTransfer.rt κ (x + y) = SymplecticTransfer.rt κ x + SymplecticTransfer.rt κ y from rfl) ▸ U.add_mem a b
    | smul a x _ b => exact (show SymplecticTransfer.rt κ (a • x) = a • SymplecticTransfer.rt κ x from rfl) ▸ U.smul_mem a b
  have USB : U ≤ SBs e l k c := Submodule.span_le.2 (by
    rintro _ ⟨κ, -, rfl⟩; exact inducedSection_rt hf.1 κ)
  have fU : f ∈ U := Submodule.subset_span ⟨1, one_mem _, funext fun g => by simp [SymplecticTransfer.rt]⟩
  let bU := Module.finBasis ℂ U
  let M : ArchimedeanGL₃ K m → Fin (Module.finrank ℂ U) → Fin (Module.finrank ℂ U) → ℂ := fun κ i j =>
    if hκ : κ ∈ ArchimedeanMaximalCompactGL K m then bU.repr ⟨SymplecticTransfer.rt κ (bU i).1, rtU κ hκ _ (bU i).2⟩ j else 0
  have law : Law M fun i => (bU i).1 := fun κ hκ i g => by
    have e0 := congrArg Subtype.val (bU.sum_repr ⟨SymplecticTransfer.rt κ (bU i).1, rtU κ hκ _ (bU i).2⟩)
    rw [Submodule.coe_sum] at e0; simp only [Submodule.coe_smul] at e0
    have e1 := congrFun e0 g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
    simp only [M, dif_pos hκ]
    exact e1.symm
  refine ⟨_, M, fun i => (bU i).1, fun i => bU.repr ⟨f, fU⟩ i, law, fun i => ⟨USB (bU i).2, kf_law law i⟩, fun g => ?_⟩
  have e0 := congrArg Subtype.val (bU.sum_repr ⟨f, fU⟩)
  rw [Submodule.coe_sum] at e0; simp only [Submodule.coe_smul] at e0
  have e1 := congrFun e0 g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
  exact e1.symm
end tup

theorem sectionTuplesFiniteDim_proof : SectionTuplesFiniteDim := by
  intro K _ _ m e l k c lN ν _ _ _ _
  exact ⟨fun ι _ M => exists_basis_section_tuples M, fun f hf => exists_section_tuple_combination hf⟩
end FontaineMazurTheory.J.InvariantApproximateIdentities
namespace FontaineMazurTheory.J
theorem invariantApproximateIdentitiesExist_holds : InvariantApproximateIdentitiesExist := InvariantApproximateIdentities.invariantApproximateIdentitiesExist_proof
theorem sectionTuplesFiniteDim_holds : SectionTuplesFiniteDim := InvariantApproximateIdentities.sectionTuplesFiniteDim_proof
end FontaineMazurTheory.J
