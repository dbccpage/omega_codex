import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.GaussianBound
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.PeriodMapDifferentiable

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem Reg.near {H : ℝ} (hH : 0 ≤ H) {Ω Ω' : Mat ℂ g} (h : Reg H Ω) (k : 2 * H * nm (Ω' - Ω) ≤ 1) :
    Reg (2 * H) Ω' := by
  intro v
  have h1 := h v
  have hq := abs_le.mp (abs_im_quadratic_form_le (Ω' - Ω) v)
  have hsplit : v ⬝ᵥ Ω'.map im *ᵥ v = v ⬝ᵥ Ω.map im *ᵥ v + v ⬝ᵥ (Ω' - Ω).map im *ᵥ v := by
    rw [← dotProduct_add, ← add_mulVec]
    congr 2
    ext i j
    simp
  have hvv := real_dotProduct_self_nonneg v
  rw [hsplit]
  have e1 := mul_nonneg hH (by linarith [hq.1] : 0 ≤ v ⬝ᵥ (Ω' - Ω).map im *ᵥ v + nm (Ω' - Ω) * (v ⬝ᵥ v))
  have e2 := mul_nonneg (by linarith : 0 ≤ 1 - 2 * H * nm (Ω' - Ω)) hvv
  nlinarith

theorem norm_thetaSeries_le_mul_pow (g : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (H : ℝ) (Ω : Mat ℂ g) x, 1 ≤ H → Reg H Ω →
    ‖thetaConstantWithChar Ω x‖ ≤ C * H ^ g := by
  refine ⟨gaussianSumConstant ^ g, one_le_pow₀ one_le_gaussianSumConstant, fun H Ω x hH h => ?_⟩
  obtain ⟨hs, hle⟩ := gaussian_sum_bound hH (fs x)
  calc ‖thetaConstantWithChar Ω x‖ ≤ ∏ i, ∑' n, gaussianWeightOneVariable H (fs x i) n :=
        tsum_of_norm_bounded hs fun l => norm_theta_term_le_prod_gaussianWeight (by linarith) h (fs x) (sn x) l
    _ ≤ (gaussianSumConstant * H) ^ g := hle
    _ = gaussianSumConstant ^ g * H ^ g := mul_pow _ _ _

theorem Sieg.exists_reg {Ω : Mat ℂ g} (h : Sieg Ω) : ∃ H, 1 ≤ H ∧ Reg H Ω := by
  set A := Ω.map im with hA
  have hpos : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v := fun v hv => by
    simpa using h.2.dotProduct_mulVec_pos hv
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ A *ᵥ v := by fun_prop
  have hhom : ∀ (c : ℝ) (v : Fin g → ℝ), (c • v) ⬝ᵥ A *ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ A *ᵥ v) := by
    intro c v
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hvv : ∀ v : Fin g → ℝ, v ⬝ᵥ v ≤ g * ‖v‖ ^ 2 := by
    intro v
    calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
      _ ≤ ∑ _i : Fin g, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at h1
          nlinarith [abs_mul_abs_self (v i), abs_nonneg (v i)]
      _ = g * ‖v‖ ^ 2 := by simp
  set S := Metric.sphere (0 : Fin g → ℝ) 1 with hS
  have hmemS : ∀ v : Fin g → ℝ, v ≠ 0 → ‖v‖⁻¹ • v ∈ S := fun v hv => by
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp [hS, norm_smul, hn]
  by_cases hne : S.Nonempty
  · obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hne hcont.continuousOn
    have hu0ne : u0 ≠ 0 := by
      rintro rfl
      simp [hS] at hu0
    have hm : 0 < u0 ⬝ᵥ A *ᵥ u0 := hpos u0 hu0ne
    set m := u0 ⬝ᵥ A *ᵥ u0 with hmdef
    refine ⟨max 1 (g / m), le_max_left _ _, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 : m ≤ (‖v‖⁻¹ • v) ⬝ᵥ A *ᵥ (‖v‖⁻¹ • v) := isMinOn_iff.mp hmin _ (hmemS v hv)
    rw [hhom, inv_pow] at h1
    have hq : m * ‖v‖ ^ 2 ≤ v ⬝ᵥ A *ᵥ v := by
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ‖v‖ ^ 2)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2
      linarith
    have hmax : (0 : ℝ) ≤ max 1 (g / m) := le_trans zero_le_one (le_max_left _ _)
    calc v ⬝ᵥ v ≤ g * ‖v‖ ^ 2 := hvv v
      _ = g / m * (m * ‖v‖ ^ 2) := by field_simp
      _ ≤ max 1 (g / m) * (v ⬝ᵥ A *ᵥ v) :=
          mul_le_mul (le_max_right _ _) hq (by positivity) hmax
  · refine ⟨1, le_rfl, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    exact absurd ⟨_, hmemS v hv⟩ hne

lemma two_mul_entrySumNorm_sub_le_one {H1 : ℝ} (hH1 : 1 ≤ H1) {Ω Ω' : Mat ℂ g}
    (h : ∀ i j, ‖Ω' i j - Ω i j‖ < 1 / (2 * H1 * ((g : ℝ) * g + 1))) : 2 * H1 * nm (Ω' - Ω) ≤ 1 := by
  have hD : 0 < 2 * H1 * ((g : ℝ) * g + 1) := mul_pos (by linarith) (by positivity)
  set ρ := 1 / (2 * H1 * ((g : ℝ) * g + 1)) with hρ
  have hn : nm (Ω' - Ω) ≤ g * g * ρ := by
    unfold nm
    calc ∑ i, ∑ j, ‖(Ω' - Ω) i j‖ ≤ ∑ _i : Fin g, ∑ _j : Fin g, ρ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [Matrix.sub_apply]; exact (h i j).le
      _ = g * g * ρ := by simp; ring
  have e : 2 * H1 * ((g : ℝ) * g * ρ) = (2 * H1 * ((g : ℝ) * g)) / (2 * H1 * ((g : ℝ) * g + 1)) := by
    rw [hρ]; field_simp
  have h2 : 2 * H1 * ((g : ℝ) * g * ρ) ≤ 1 := by
    rw [e, div_le_one hD]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc 2 * H1 * nm (Ω' - Ω) ≤ 2 * H1 * ((g : ℝ) * g * ρ) :=
        mul_le_mul_of_nonneg_left hn (by linarith)
    _ ≤ 1 := h2

noncomputable def thetaTermOfEntries (x : Fin (g + g) → ℝ) (l : Fin g → ℤ) (M : Fin g → Fin g → ℂ) : ℂ :=
  cexp (Real.pi * I * ((zc l + rc (fs x)) ⬝ᵥ (of M) *ᵥ (zc l + rc (fs x))
    + ((2 : ℂ) • zc l + rc (fs x)) ⬝ᵥ rc (sn x)))

noncomputable def thetaTermLinearPart (x : Fin (g + g) → ℝ) (l : Fin g → ℤ) : ℂ :=
  ((2 : ℂ) • zc l + rc (fs x)) ⬝ᵥ rc (sn x)

lemma norm_thetaTermOfEntries_le {H : ℝ} (hH : 0 < H) (x : Fin (g + g) → ℝ) (l : Fin g → ℤ)
    (M : Fin g → Fin g → ℂ) (h : Reg H (of M)) : ‖thetaTermOfEntries x l M‖ ≤ ∏ i, gaussianWeightOneVariable H (fs x i) (l i) :=
  norm_theta_term_le_prod_gaussianWeight hH h (fs x) (sn x) l

theorem thetaSeries_continuousAt {H : ℝ} (hH : 0 ≤ H) {Ω : Mat ℂ g} (h : Reg H Ω) (x) :
    ContinuousAt (fun q : Mat ℂ g × (Fin (g + g) → ℝ) => thetaConstantWithChar q.1 q.2) (Ω, x) := by
  have hH1' : 1 ≤ H + 1 := by linarith
  have h1 : Reg (H + 1) Ω := reg_mono_of_le hH (by linarith) h
  have hD : 0 < 2 * (H + 1) * ((g : ℝ) * g + 1) := mul_pos (by linarith) (by positivity)
  have hρ0 : 0 < 1 / (2 * (H + 1) * ((g : ℝ) * g + 1)) := div_pos one_pos hD
  have hsn : ∀ᶠ q in nhds (Ω, x), (∀ i j, ‖q.1 i j - Ω i j‖ < 1 / (2 * (H + 1) * ((g : ℝ) * g + 1)))
      ∧ ∀ i, |q.2 i - x i| < 1 := by
    refine Filter.Eventually.and ?_ ?_
    · refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      have hc : Continuous fun q : Mat ℂ g × (Fin (g + g) → ℝ) => ‖q.1 i j - Ω i j‖ := by fun_prop
      exact (hc.tendsto _).eventually_lt_const (by simpa using hρ0)
    · refine Filter.eventually_all.2 fun i => ?_
      have hc : Continuous fun q : Mat ℂ g × (Fin (g + g) → ℝ) => |q.2 i - x i| := by fun_prop
      exact (hc.tendsto _).eventually_lt_const (by simp)
  refine ContinuousOn.continuousAt (continuousOn_tsum
    (f := fun (l : Fin g → ℤ) (q : Mat ℂ g × (Fin (g + g) → ℝ)) => thetaTermOfEntries q.2 l q.1)
    (u := fun l => ∏ i, (Real.exp Real.pi * gaussianWeightOneVariable (2 * (2 * (H + 1))) (fs x i) (l i)))
    (fun l => ?_) ?_ ?_) hsn
  · apply Continuous.continuousOn
    simp only [thetaTermOfEntries, dotProduct, mulVec, zc, rc, fs, sn, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      of_apply]
    fun_prop
  · exact (hasSum_pi_prod_of_nonneg g _ _ (fun i k => mul_nonneg (Real.exp_pos _).le (gaussianWeightOneVariable_nonneg _ _ _))
      (fun i => ((gaussianWeightOneVariable_tsum_le (by linarith) (fs x i)).1.hasSum.mul_left _))).summable
  · intro l q hq
    have hreg : Reg (2 * (H + 1)) q.1 := Reg.near (by linarith) h1 (two_mul_entrySumNorm_sub_le_one hH1' hq.1)
    refine (norm_thetaTermOfEntries_le (by linarith) q.2 l q.1 hreg).trans ?_
    exact Finset.prod_le_prod₀ (fun i _ => gaussianWeightOneVariable_nonneg _ _ _)
      fun i _ => gaussianWeightOneVariable_shift_le (by linarith) (hq.2 (Fin.castAdd g i)).le (l i)

noncomputable def thetaQuadraticFormCLM (t : Fin g → ℝ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, ((t i : ℂ) * (t j : ℂ)) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i : (Fin g → Fin g → ℂ) →L[ℂ] (Fin g → ℂ)))

lemma thetaQuadraticFormCLM_apply (t : Fin g → ℝ) (M : Fin g → Fin g → ℂ) :
    thetaQuadraticFormCLM t M = rc t ⬝ᵥ (of M) *ᵥ rc t := by
  simp only [thetaQuadraticFormCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, mulVec,
    rc, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma norm_thetaQuadraticFormCLM_le (t : Fin g → ℝ) : ‖thetaQuadraticFormCLM t‖ ≤ (∑ i, |t i|) ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => ?_
  rw [thetaQuadraticFormCLM_apply]
  calc ‖rc t ⬝ᵥ (of M) *ᵥ rc t‖ = ‖∑ i, ∑ j, (t i : ℂ) * (M i j * (t j : ℂ))‖ := by
        simp only [dotProduct, mulVec, rc, of_apply, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |t i| * (‖M‖ * |t j|) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have : ‖M i j‖ ≤ ‖M‖ := (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
        gcongr
    _ = (∑ i, |t i|) ^ 2 * ‖M‖ := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring

lemma thetaTermOfEntries_eq (x : Fin (g + g) → ℝ) (l : Fin g → ℤ) :
    thetaTermOfEntries x l = fun M => cexp (Real.pi * I * (thetaQuadraticFormCLM (shiftedIntegerVector l (fs x)) M + thetaTermLinearPart x l)) := by
  funext M
  simp only [thetaTermOfEntries, thetaTermLinearPart, thetaQuadraticFormCLM_apply, intVector_add_realVector_eq_shifted]

theorem thetaSeries_differentiableAt {H : ℝ} (hH : 0 ≤ H) {Ω : Mat ℂ g} (h : Reg H Ω) (x) :
    DifferentiableAt ℂ (fun M : Fin g → Fin g → ℂ => thetaConstantWithChar (of M) x) (of.symm Ω) := by
  have hH1' : 1 ≤ H + 1 := by linarith
  have h1 : Reg (H + 1) Ω := reg_mono_of_le hH (by linarith) h
  have hD : 0 < 2 * (H + 1) * ((g : ℝ) * g + 1) := mul_pos (by linarith) (by positivity)
  have hρ0 : 0 < 1 / (2 * (H + 1) * ((g : ℝ) * g + 1)) := div_pos one_pos hD
  set ρ := 1 / (2 * (H + 1) * ((g : ℝ) * g + 1)) with hρ
  have hderiv : ∀ l M, HasFDerivAt (thetaTermOfEntries x l)
      (cexp (Real.pi * I * (thetaQuadraticFormCLM (shiftedIntegerVector l (fs x)) M + thetaTermLinearPart x l)) •
        ((Real.pi * I : ℂ) • thetaQuadraticFormCLM (shiftedIntegerVector l (fs x)))) M := fun l M => by
    rw [thetaTermOfEntries_eq]
    exact (((thetaQuadraticFormCLM (shiftedIntegerVector l (fs x))).hasFDerivAt.add_const (thetaTermLinearPart x l)).const_mul
      (Real.pi * I : ℂ)).cexp
  have hreg : ∀ M ∈ Metric.ball (of.symm Ω) ρ, Reg (2 * (H + 1)) (of M) := fun M hM => by
    refine Reg.near (by linarith) h1 (two_mul_entrySumNorm_sub_le_one hH1' fun i j => ?_)
    have h2 : ‖M - of.symm Ω‖ < ρ := by rw [← dist_eq_norm]; exact hM
    have h3 : ‖(M - of.symm Ω) i j‖ ≤ ‖M - of.symm Ω‖ :=
      (norm_le_pi_norm ((M - of.symm Ω) i) j).trans (norm_le_pi_norm _ i)
    exact lt_of_le_of_lt h3 h2
  have hpi : ‖(Real.pi * I : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
  have hbound : ∀ l, ∀ M ∈ Metric.ball (of.symm Ω) ρ,
      ‖cexp (Real.pi * I * (thetaQuadraticFormCLM (shiftedIntegerVector l (fs x)) M + thetaTermLinearPart x l)) •
        ((Real.pi * I : ℂ) • thetaQuadraticFormCLM (shiftedIntegerVector l (fs x)))‖
        ≤ g * (4 * (H + 1)) * ∏ i, gaussianWeightOneVariable (4 * (H + 1)) (fs x i) (l i) := by
    intro l M hM
    have hT0 : 0 ≤ shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x) := real_dotProduct_self_nonneg _
    have hn1 : ‖cexp (Real.pi * I * (thetaQuadraticFormCLM (shiftedIntegerVector l (fs x)) M + thetaTermLinearPart x l))‖
        ≤ Real.exp (-(Real.pi * (shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)) / (2 * (H + 1)))) := by
      rw [thetaQuadraticFormCLM_apply, norm_cexp_quadratic_form (of M) _ (thetaTermLinearPart x l) (theta_linear_part_im_eq_zero l (fs x) (sn x))]
      exact exp_neg_im_form_le_exp_neg_dotProduct (by linarith) (hreg M hM) _
    have hn2 : ‖thetaQuadraticFormCLM (shiftedIntegerVector l (fs x))‖
        ≤ g * (shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)) := by
      refine (norm_thetaQuadraticFormCLM_le _).trans ?_
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |shiftedIntegerVector l (fs x) i|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at this
      rw [dotProduct_self_eq_sum_sq]; exact this
    have hE := mul_exp_neg_le_exp_neg_half (H := H + 1) (by linarith) hT0
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc _ = ‖cexp (Real.pi * I * (thetaQuadraticFormCLM (shiftedIntegerVector l (fs x)) M + thetaTermLinearPart x l))‖ *
            (Real.pi * ‖thetaQuadraticFormCLM (shiftedIntegerVector l (fs x))‖) := by
          rw [norm_smul, norm_smul, hpi]
      _ ≤ Real.exp (-(Real.pi * (shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)) / (2 * (H + 1)))) *
            (Real.pi * (g * (shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)))) := by
          gcongr
      _ = Real.pi * g * ((shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)) *
            Real.exp (-(Real.pi * (shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)) / (2 * (H + 1))))) := by
          ring
      _ ≤ Real.pi * g * (4 * (H + 1) / Real.pi *
            Real.exp (-(Real.pi * (shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)) / (4 * (H + 1))))) := by
          gcongr
      _ = g * (4 * (H + 1)) *
            Real.exp (-(Real.pi * (shiftedIntegerVector l (fs x) ⬝ᵥ shiftedIntegerVector l (fs x)) / (4 * (H + 1)))) := by
          field_simp
      _ = g * (4 * (H + 1)) * ∏ i, gaussianWeightOneVariable (4 * (H + 1)) (fs x i) (l i) := by
          rw [exp_neg_dotProduct_eq_prod_gaussianWeight]
  have hu : Summable fun l : Fin g → ℤ => (g : ℝ) * (4 * (H + 1)) * ∏ i, gaussianWeightOneVariable (4 * (H + 1)) (fs x i) (l i) :=
    (gaussian_sum_bound (by linarith) (fs x)).1.summable.mul_left _
  have hf0 : Summable fun l => thetaTermOfEntries x l (of.symm Ω) :=
    Summable.of_norm_bounded (gaussian_sum_bound hH1' (fs x)).1.summable
      (fun l => norm_thetaTermOfEntries_le (by linarith) x l _ h1)
  have key := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (of.symm Ω) ρ).isPreconnected (fun l M _ => hderiv l M) hbound
    (Metric.mem_ball_self hρ0) hf0 (Metric.mem_ball_self hρ0)
  exact key.differentiableAt

theorem norm_thetaSeries_period_le (hg : 0 < g) : ∃ (A : ℝ) (a : ℕ), 1 ≤ A ∧ ∀ (s : Mat ℝ (g + g)) x, IsSymplecticMatrix s →
    ‖thetaConstantWithChar (per (cx s)) x‖ ≤ A * nm s ^ a := by
  obtain ⟨C, hC, hb⟩ := per_bound g
  obtain ⟨Cv, hCv, hv⟩ := norm_thetaSeries_le_mul_pow g
  have hC3 : 1 ≤ C ^ 3 + C ^ 2 := by
    have := one_le_pow₀ (n := 3) hC; have := sq_nonneg C; linarith
  refine ⟨Cv * (C ^ 3 + C ^ 2) ^ g, 6 * g, one_le_mul_of_one_le_of_one_le hCv (one_le_pow₀ hC3),
    fun s x hs => ?_⟩
  obtain ⟨hN, hR⟩ := hb s hs
  have hX0 : 0 ≤ nm s := entrySumNorm_nonneg s
  have hH0 : 0 ≤ C * nm s ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h1 : 1 ≤ C * nm s ^ 2 * nm (per (cx s)) := one_le_mul_matrixNorm_of_reg hg hH0 hR
  have h6 : 1 ≤ C ^ 2 * nm s ^ 6 := by
    calc 1 ≤ C * nm s ^ 2 * nm (per (cx s)) := h1
      _ ≤ C * nm s ^ 2 * (C * nm s ^ 4) := mul_le_mul_of_nonneg_left hN hH0
      _ = C ^ 2 * nm s ^ 6 := by ring
  have h2 := sq_le_sq_mul_pow_six hC hX0 h6
  have h3 : C * nm s ^ 2 ≤ C ^ 3 * nm s ^ 6 := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ C)
    have e : C * (C ^ 2 * nm s ^ 6) = C ^ 3 * nm s ^ 6 := by ring
    linarith
  have hH : C * nm s ^ 2 + 1 ≤ (C ^ 3 + C ^ 2) * nm s ^ 6 := by
    have e : (C ^ 3 + C ^ 2) * nm s ^ 6 = C ^ 3 * nm s ^ 6 + C ^ 2 * nm s ^ 6 := by ring
    linarith
  have hreg := reg_mono_of_le hH0 (by linarith : C * nm s ^ 2 ≤ C * nm s ^ 2 + 1) hR
  have hb2 := hv (C * nm s ^ 2 + 1) (per (cx s)) x (by linarith) hreg
  calc ‖thetaConstantWithChar (per (cx s)) x‖ ≤ Cv * (C * nm s ^ 2 + 1) ^ g := hb2
    _ ≤ Cv * ((C ^ 3 + C ^ 2) * nm s ^ 6) ^ g := by gcongr
    _ = Cv * (C ^ 3 + C ^ 2) ^ g * nm s ^ (6 * g) := by rw [mul_pow, ← pow_mul]; ring

theorem holomorphic_thetaSeries_period (x : Fin (g + g) → ℝ) : Hol fun T => thetaConstantWithChar (per T) x := by
  refine ⟨fun T hT => ?_, fun T T' _ h => by simp only [period_eq_of_sim h]⟩
  obtain ⟨s, hs, hsim⟩ := hT
  obtain ⟨C, hC, hb⟩ := per_bound g
  have hreg : Reg (C * nm s ^ 2) (per T) := by rw [period_eq_of_sim hsim]; exact (hb s hs).2
  have hv := thetaSeries_differentiableAt (mul_nonneg (by linarith) (sq_nonneg _)) hreg x
  have hφ := differentiableAt_period_map (period_block_det_ne_zero_of_sim hsim (period_block_det_ne_zero_of_symplectic s hs))
  exact hv.comp (of.symm T) hφ

end MumfordTateTateForms
