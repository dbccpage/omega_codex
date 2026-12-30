import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Gaussian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι]

theorem hasSum_integral_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → ℝ) → E}
    (hf : Integrable f) :
    HasSum (fun m : ι → ℤ => ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (-1) 0}, f (Int.cast ∘ m + x))
      (∫ x, f x) := by
  have hm : Measurable fun (x : ι → ℝ) i => ⌈x i⌉ := by fun_prop
  have := hasSum_integral_iUnion (fun m => hm (measurableSet_singleton m))
    (pairwise_disjoint_fiber _) hf.integrableOn
  rw [← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, setIntegral_univ] at this
  refine this.congr_fun fun m => ?_
  rw [← (measurePreserving_add_left volume (Int.cast ∘ m)).setIntegral_preimage_emb
    (measurableEmbedding_addLeft _) f]
  congr 2
  ext x
  simp [funext_iff]

open UnitAddTorus in
theorem poisson {f : (ι → ℝ) → ℂ} (hf : Integrable f)
    (hc : Continuous fun x => ∑' m : ι → ℤ, f (Int.cast ∘ m + x)) {c : (ι → ℤ) → ℂ} (hs : Summable c)
    (h : ∀ k, ∫ x, f x * e (x ⬝ᵥ (Int.cast ∘ k) : ℝ) = c k) (a : ι → ℝ) :
    HasSum (fun k => c k * e (-(a ⬝ᵥ (Int.cast ∘ k)) : ℝ)) (∑' m : ι → ℤ, f (Int.cast ∘ m + a)) := by
  obtain ⟨F, hF⟩ : ∃ F : C(UnitAddTorus ι, ℂ),
      ∀ x : ι → ℝ, F (fun i => x i) = ∑' m : ι → ℤ, f (Int.cast ∘ m + x) := by
    let q : C(ι → ℝ, UnitAddTorus ι) := ⟨fun x i => x i, by fun_prop⟩
    have hq : Topology.IsQuotientMap q :=
      (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
    suffices H : Function.FactorsThrough (ContinuousMap.mk _ hc) q from
      ⟨hq.lift _ H, DFunLike.congr_fun (hq.lift_comp _ H)⟩
    intro x y hxy
    choose k hk using fun i => AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrFun hxy i))
    refine ((Equiv.addRight k).tsum_eq _).symm.trans (tsum_congr fun m => congrArg f ?_)
    ext i
    simp [show (k i : ℝ) = -x i + y i by simpa using hk i, add_assoc]
  have he (k : ι → ℤ) (x : ι → ℝ) : mFourier k (fun i => x i) = e (x ⬝ᵥ (Int.cast ∘ k) : ℝ) := by
    simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum, e]
    simp [dotProduct, Finset.mul_sum, mul_assoc, mul_comm (k _ : ℂ)]
  have hk (k : ι → ℤ) : mFourierCoeff F (-k) = c k := by
    have hg : Integrable fun x => f x * e (x ⬝ᵥ (Int.cast ∘ k) : ℝ) :=
      hf.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => (norm_e_ofReal _).le)
    rw [mFourierCoeff_eq_integral _ _ fun _ => -1, ← h, ← (hasSum_integral_cube hg).tsum_eq,
      integral_tsum_of_summable_integral_norm (fun m => (hg.comp_add_left _).integrableOn)
        (hasSum_integral_cube hg.norm).summable, neg_add_cancel]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [neg_neg, he, hF, smul_eq_mul, mul_comm, ← tsum_mul_right]
    refine tsum_congr fun m => congrArg _ (e_congr (m ⬝ᵥ k) ?_).symm
    rw [add_comm, add_dotProduct]
    simp [dotProduct]
  have := hasSum_mFourier_series_apply_of_summable (f := F)
    ((Equiv.neg _).summable_iff.1 (hs.congr fun k => (hk k).symm)) fun i => a i
  rw [hF, ← (Equiv.neg _).hasSum_iff] at this
  exact this.congr_fun fun k => by simp [hk, he, dotProduct]

variable [DecidableEq ι] {M : Matrix ι ι ℝ}

open scoped MatrixOrder in
theorem exists_eq_transpose_mul (h : M.PosDef) : ∃ B : Matrix ι ι ℝ, B.det ≠ 0 ∧ M = Bᵀ * B := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg
  exact ⟨B, right_ne_zero_of_mul (det_mul _ B ▸ h.det_pos.ne'), rfl⟩

theorem gaussian_transpose_mul (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    gaussian (Bᵀ * B) x = gaussian 1 (B *ᵥ x) := by
  rw [gaussian, gaussian, one_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem integral_gaussian_one (b : ι → ℝ) : ∫ x, gaussian 1 x * e (x ⬝ᵥ b : ℝ) = gaussian 1 b := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp
  convert GaussianFourier.integral_cexp_neg_mul_sum_add (b := Real.pi) Real.pi_pos
    fun i => 2 * Real.pi * Complex.I * b i using 1
  · congr 1 with x
    simp [gaussian, e, dotProduct, Complex.exp_add, sq, Finset.mul_sum, mul_assoc, mul_comm (b _ : ℂ)]
  · simp only [gaussian, one_mulVec, dotProduct, div_self hπ, Complex.one_cpow, one_mul, mul_pow,
      ← Finset.mul_sum, ← sq, Complex.I_sq]
    push_cast
    congr 1
    field_simp
    ring

theorem integral_gaussian_mul_e (h : M.PosDef) (b : ι → ℝ) :
    ∫ x, gaussian M x * e (x ⬝ᵥ b : ℝ) = ((√M.det)⁻¹ * gaussian M⁻¹ b : ℝ) := by
  obtain ⟨B, hB, rfl⟩ := exists_eq_transpose_mul h
  have := integral_map (μ := volume) (toLin' B).continuous_of_finiteDimensional.aemeasurable
    (f := fun x => gaussian 1 x * e (x ⬝ᵥ B⁻¹ᵀ *ᵥ b : ℝ))
    (Continuous.aestronglyMeasurable (by unfold gaussian; fun_prop))
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hB, integral_smul_measure, integral_gaussian_one] at this
  simp only [toLin'_apply, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul B hB.isUnit, one_mulVec, ← gaussian_transpose_mul, transpose_transpose] at this
  simp [← this, Real.sqrt_mul_self_eq_abs, Matrix.mul_inv_rev, transpose_nonsing_inv]

theorem poisson_gaussian (h : M.PosDef) (a b : ι → ℝ) :
    HasSum (fun k : ι → ℤ =>
        ((√M.det)⁻¹ * gaussian M⁻¹ (Int.cast ∘ k + b) : ℝ) * e (-(a ⬝ᵥ (Int.cast ∘ k)) : ℝ))
      (∑' m : ι → ℤ, gaussian M (Int.cast ∘ m + a) * e ((Int.cast ∘ m + a) ⬝ᵥ b : ℝ)) := by
  refine poisson (f := fun x => gaussian M x * e (x ⬝ᵥ b : ℝ)) (.of_integral_ne_zero ?_)
    (continuous_iff_continuousAt.2 fun x => ?_)
    (Complex.summable_ofReal.2 (((isPositive_of_posDef h.inv).summable b).mul_left _)) (fun k => ?_) a
  · simp [integral_gaussian_mul_e h, (gaussian_pos _ _).ne', Real.sqrt_ne_zero'.2 h.det_pos]
  · exact continuousAt_tsum_of_gaussian (M := fun _ => M) (isPositive_of_posDef h) continuous_const
      continuous_id (fun m => by unfold gaussian; fun_prop) fun _ _ => norm_gaussian_mul_e _ _ _
  · rw [← integral_gaussian_mul_e h, add_comm]
    simp [e_add, mul_assoc]

theorem inv_smul_of_posDef (h : M.PosDef) {t : ℝ} (ht : t ≠ 0) : (t • M)⁻¹ = t⁻¹ • M⁻¹ :=
  inv_eq_right_inv (by simp [mul_nonsing_inv M h.det_pos.ne'.isUnit, ht])

theorem tsum_gaussian_smul_le (h : M.PosDef) {t : ℝ} (h₀ : 0 < t) (h₁ : t ≤ 1) :
    ∑' m : ι → ℤ, gaussian (t • M) (Int.cast ∘ m) ≤
      (√(t ^ Fintype.card ι))⁻¹ * ∑' m : ι → ℤ, gaussian M (Int.cast ∘ m) := by
  have H {M : Matrix ι ι ℝ} (h : M.PosDef) :
      HasSum (fun k : ι → ℤ => (√M.det)⁻¹ * gaussian M⁻¹ (Int.cast ∘ k))
        (∑' m : ι → ℤ, gaussian M (Int.cast ∘ m)) := by
    rw [← Complex.hasSum_ofReal, Complex.ofReal_tsum]
    simpa using poisson_gaussian h 0 0
  refine hasSum_le (fun k => ?_) (H (h.smul h₀)) ((H h).mul_left _)
  rw [det_smul, Real.sqrt_mul (by positivity), mul_inv, mul_assoc, inv_smul_of_posDef h h₀.ne', gaussian,
    gaussian, smul_mulVec, dotProduct_smul]
  gcongr
  exact le_mul_of_one_le_left (h.inv.posSemidef.dotProduct_mulVec_nonneg _) ((one_le_inv₀ h₀).2 h₁)

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
