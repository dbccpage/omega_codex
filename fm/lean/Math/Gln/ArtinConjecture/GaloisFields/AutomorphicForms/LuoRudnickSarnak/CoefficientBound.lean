import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LuoRudnickSarnak.GaussianMean
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
set_option autoImplicit false
open Filter Topology Complex MeasureTheory
open scoped Real
noncomputable section
namespace ArtinGaloisProofs.LuoRudnickSarnakBound₂

theorem shift {H : ℂ → ℂ} (dH : Differentiable ℂ H) {c : ℝ} (hc : 0 ≤ c) {K : ℝ → ℝ} (hK : Tendsto K atTop (𝓝 0))
    (hb : ∀ x t : ℝ, 0 ≤ x → x ≤ c → 1 ≤ |t| → ‖H (pt x t)‖ ≤ K |t|)
    (i0 : Integrable fun t : ℝ => H (pt 0 t)) (ic : Integrable fun t : ℝ => H (pt c t)) :
    ∫ t : ℝ, H (pt c t) = ∫ t : ℝ, H (pt 0 t) := by
  have e : ∀ R : ℝ, (∫ x in (0 : ℝ)..c, H (pt x (-R))) - (∫ x in (0 : ℝ)..c, H (pt x R)) +
      I • (∫ y in (-R)..R, H (pt c y)) - I • (∫ y in (-R)..R, H (pt 0 y)) = 0 := fun R => by
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H (pt 0 (-R)) (pt c R) dH.differentiableOn
    simpa [pt] using this
  have hz : ∀ s : ℝ, |s| = 1 → Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..c, H (pt x (s * R))) atTop (𝓝 0) := fun s hs => by
    refine squeeze_zero_norm' (a := fun R => K R * |c - 0|) ?_ (by simpa using hK.mul_const |c - 0|)
    filter_upwards [eventually_ge_atTop 1] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hc] at hx
    have a : |s * R| = R := by rw [abs_mul, hs, one_mul, abs_of_nonneg (by linarith)]
    simpa [a] using hb x (s * R) hx.1.le hx.2 (by rwa [a])
  have l1 := hz (-1) (by simp)
  have l2 := hz 1 (by simp)
  simp only [neg_one_mul, one_mul] at l1 l2
  have l3 := (intervalIntegral_tendsto_integral ic tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have l4 := (intervalIntegral_tendsto_integral i0 tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have l := ((l1.sub l2).add l3).sub l4
  simp only [id, e, sub_zero, zero_add] at l
  have := tendsto_nhds_unique l tendsto_const_nhds
  simp only [smul_eq_mul, sub_eq_zero] at this
  exact mul_left_cancel₀ I_ne_zero this

theorem integral_poly_mul_gaussian_scale_le (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t : ℝ, (1 + |t|) ^ N * Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) ≤
      T ^ (N + 1) * ∫ y : ℝ, (1 + |y|) ^ N * Real.exp (-(1 / 4) * y ^ 2) := by
  have T0 : 0 < T := by linarith
  have h := Measure.integral_comp_div (fun y : ℝ => (1 + |y|) ^ N * Real.exp (-(1 / 4) * y ^ 2)) T
  rw [abs_of_pos T0, smul_eq_mul] at h
  have eT : T ^ (N + 1) * ∫ y : ℝ, (1 + |y|) ^ N * Real.exp (-(1 / 4) * y ^ 2) =
      T ^ N * ∫ t : ℝ, (1 + |t / T|) ^ N * Real.exp (-(1 / 4) * (t / T) ^ 2) := by rw [h, pow_succ]; ring
  rw [eT, ← integral_const_mul]
  refine integral_mono (integrable_poly_mul_gaussian N (by positivity)) (((integrable_poly_mul_gaussian N (by norm_num)).comp_div T0.ne').const_mul _) fun t => ?_
  simp only [abs_div, abs_of_pos T0]
  rw [← mul_assoc, ← mul_pow, show -(1 / 4) * (t / T) ^ 2 = -(1 / (4 * T ^ 2)) * t ^ 2 by field_simp]
  gcongr
  rw [mul_add, mul_one, mul_div_cancel₀ _ T0.ne']
  linarith

variable {P : Type} [Countable P] {w lam : P → ℝ}

theorem key (h0 : ∀ p, 0 ≤ w p) (hl : ∀ p, 0 ≤ lam p)
    (hs : ∀ c : ℝ, 1 < c → Summable fun p => w p * Real.exp (-c * lam p))
    {f : ℂ → ℂ} (df : Differentiable ℂ f) {C : ℝ} {N : ℕ}
    (hf : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ C * (1 + |s.im|) ^ N)
    (he : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * cexp (ser w lam s)) :
    ∃ C' δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p, w p ≤ C' * Real.exp ((1 - δ) * lam p) := by
  classical
  set η : ℝ := 1 / (N + 1) with hη
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; simp
  set c : ℝ := 1 + η / 2 with hc
  have c1 : 1 < c := by linarith
  have c2 : c ≤ 2 := by linarith
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hf 0 (by simp) (by simp))
  set K0 : ℝ := ∫ y : ℝ, (1 + |y|) ^ N * Real.exp (-(1 / 4) * y ^ 2) with hK0
  set G : ℝ := ∫ t : ℝ, Real.exp (-(1 / 4) * t ^ 2) with hG
  have G0 : 0 ≤ G := integral_nonneg fun t => (Real.exp_pos _).le
  have K00 : 0 ≤ K0 := integral_nonneg fun t => by positivity
  set A : ℝ := ∑' p, w p * Real.exp (-c * lam p)
  refine ⟨2 * C * K0 + Real.exp A * Real.exp (c ^ 2 / 4) * G, η / 2, by linarith, by linarith, fun p => ?_⟩
  set L := lam p with hLdef
  have L0 : 0 ≤ L := hl p
  set T : ℝ := Real.exp (η * L) with hTdef
  have T0 : 0 < T := Real.exp_pos _
  have T1 : 1 ≤ T := Real.one_le_exp (by positivity)
  set a : ℝ := 1 / (4 * T ^ 2) with ha'
  have a0 : 0 < a := by positivity
  have a1 : a ≤ 1 / 4 := by
    rw [ha']; gcongr; nlinarith
  set μ : ℝ := Real.exp (a - 1 / 4) with hμ
  have μ0 : 0 ≤ μ := (Real.exp_pos _).le
  have μ1 : μ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set g : ℂ → ℂ := fun s => wt a L s - μ * wt (1 / 4) L s with hg
  have g1 : g 1 = 0 := by
    simp only [hg, wt, hμ, Complex.ofReal_exp, ← Complex.exp_add]
    rw [sub_eq_zero]
    congr 1
    push_cast
    ring
  have dg : Differentiable ℂ g := (diff_wt a L).sub ((diff_wt _ L).const_mul _)
  set H : ℂ → ℂ := fun s => f s * dslope g 1 s with hH
  have dH : Differentiable ℂ H := df.mul
    (differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2 dg.differentiableOn))
  have cl : ∀ x, Continuous fun t : ℝ => H (pt x t) := fun x => dH.continuous.comp (cont_pt x)
  set M : ℝ := 2 * C * Real.exp (4 / 4 + 2 * L) with hM
  have gb : ∀ x t : ℝ, ‖g (pt x t)‖ ≤ 2 * (Real.exp (1 / 4 * x ^ 2 + x * L) * Real.exp (-a * t ^ 2)) := fun x t => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg μ0, norm_wt, norm_wt, two_mul]
    refine add_le_add (by gcongr) ((mul_le_of_le_one_left (by positivity) μ1).trans ?_)
    gcongr
  have Hb : ∀ x t κ : ℝ, 0 ≤ x → x ≤ 2 → 0 < κ → κ ≤ ‖pt x t - 1‖ → ‖H (pt x t)‖ ≤
      2 * C / κ * Real.exp (1 / 4 * x ^ 2 + x * L) * ((1 + |t|) ^ N * Real.exp (-a * t ^ 2)) := by
    intro x t κ x0 x2 κ0 hκ
    have ne : pt x t ≠ 1 := fun h => by simp [h] at hκ; linarith
    simp only [hH, dslope_of_ne _ ne, slope, g1, vsub_eq_sub, sub_zero, smul_eq_mul]
    rw [norm_mul, norm_mul, norm_inv]
    have f1 : ‖f (pt x t)‖ ≤ C * (1 + |t|) ^ N := by simpa [pt] using hf (pt x t) (by simpa [pt]) (by simpa [pt])
    calc ‖f (pt x t)‖ * (‖pt x t - 1‖⁻¹ * ‖g (pt x t)‖)
        ≤ (C * (1 + |t|) ^ N) * (κ⁻¹ * (2 * (Real.exp (1 / 4 * x ^ 2 + x * L) * Real.exp (-a * t ^ 2)))) := by
          gcongr
          exact gb x t
      _ = _ := by ring
  have k0 : ∀ t : ℝ, (1 : ℝ) ≤ ‖pt 0 t - 1‖ := fun t => by
    have := Complex.abs_re_le_norm (pt 0 t - 1)
    simpa [pt] using this
  have kc : ∀ t : ℝ, η / 2 ≤ ‖pt c t - 1‖ := fun t => by
    have := Complex.abs_re_le_norm (pt c t - 1)
    simpa [pt, hc, abs_of_pos (half_pos η0)] using this
  have B0 : ∀ t : ℝ, ‖H (pt 0 t)‖ ≤ 2 * C * ((1 + |t|) ^ N * Real.exp (-a * t ^ 2)) := fun t => by
    simpa using Hb 0 t 1 le_rfl (by norm_num) one_pos (k0 t)
  have i0 : Integrable fun t : ℝ => H (pt 0 t) := Integrable.mono' ((integrable_poly_mul_gaussian N a0).const_mul _)
    (cl 0).aestronglyMeasurable (Eventually.of_forall B0)
  have ic : Integrable fun t : ℝ => H (pt c t) := Integrable.mono' ((integrable_poly_mul_gaussian N a0).const_mul _)
    (cl c).aestronglyMeasurable (Eventually.of_forall fun t => Hb c t _ (by linarith) c2 (half_pos η0) (kc t))
  have hK : Tendsto (fun t : ℝ => M * (Real.exp ((N : ℝ) ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2))) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg
      (show -(a / 2) < 0 by linarith))).const_mul (Real.exp ((N : ℝ) ^ 2 / (2 * a)))).const_mul M
    simpa using this
  have sh := shift dH (by linarith : 0 ≤ c) hK (fun x t x0 xc t1 => by
    refine (Hb x t 1 x0 (by linarith) one_pos (t1.trans ?_)).trans ?_
    · simpa [pt] using Complex.abs_im_le_norm (pt x t - 1)
    · rw [div_one, sq_abs]
      refine mul_le_mul ?_ (poly_mul_gaussian_le N a0 t) (by positivity) (by positivity)
      rw [hM]
      gcongr
      · nlinarith
      · linarith) i0 ic
  have ns := norm_ser h0 (hs c c1)
  have ce : ∀ t, ser w lam (pt c t) = ser w lam (pt c t) ∧ H (pt c t) =
      cexp (ser w lam (pt c t)) * wt a L (pt c t) - μ * (cexp (ser w lam (pt c t)) * wt (1 / 4) L (pt c t)) := fun t => by
    refine ⟨rfl, ?_⟩
    have ne : pt c t - 1 ≠ 0 := norm_pos_iff.1 ((half_pos η0).trans_le (kc t))
    simp only [hH, dslope_of_ne _ (sub_ne_zero.1 ne), slope, g1, vsub_eq_sub, sub_zero, smul_eq_mul]
    rw [he (pt c t) (by simpa [pt] using c1)]
    simp only [hg]
    field_simp
  have cs : Continuous fun t : ℝ => ser w lam (pt c t) := by
    refine continuous_tsum (fun q => ?_) (hs c c1) fun q t => (norm_dirichletTerm₂ h0 c t q).le
    unfold pt; fun_prop
  have iw : ∀ b : ℝ, 0 < b → Integrable fun t : ℝ => cexp (ser w lam (pt c t)) * wt b L (pt c t) := fun b hb => by
    refine Integrable.mono' (((integrable_exp_neg_mul_sq hb).const_mul (Real.exp (b * c ^ 2 + c * L))).const_mul (Real.exp A))
      (cs.cexp.mul ((diff_wt b L).continuous.comp (cont_pt c))).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp, norm_wt]
    gcongr
    exact (Complex.re_le_norm _).trans (ns t)
  simp only [fun t => (ce t).2] at sh
  rw [integral_sub (iw a a0) ((iw _ (by norm_num)).const_mul _), integral_const_mul, sub_eq_iff_eq_add] at sh
  have up : (∫ t : ℝ, cexp (ser w lam (pt c t)) * wt a L (pt c t)).re ≤
      2 * C * (T ^ (N + 1) * K0) + Real.exp A * Real.exp (1 / 4 * c ^ 2 + c * L) * G := by
    refine (Complex.re_le_norm _).trans ?_
    rw [sh]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_integral_le_of_norm_le ((integrable_poly_mul_gaussian N a0).const_mul _) (Eventually.of_forall B0)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_poly_mul_gaussian_scale_le N T1) (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg μ0]
      refine (mul_le_of_le_one_left (norm_nonneg _) μ1).trans ?_
      refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
        (Real.exp A * Real.exp (1 / 4 * c ^ 2 + c * L))) (Eventually.of_forall fun t => ?_)).trans_eq (integral_const_mul _ _)
      rw [norm_mul, Complex.norm_exp, norm_wt, mul_assoc]
      gcongr
      exact (Complex.re_le_norm _).trans (ns t)
  have lo := pos h0 (hs c c1) a0 p rfl
  have sT : T ≤ Real.sqrt (π / a) := by
    apply Real.le_sqrt_of_sq_le
    rw [ha', div_div_eq_mul_div, div_one]
    nlinarith [Real.pi_gt_three, sq_nonneg T]
  have main : w p * T ≤ 2 * C * (T ^ (N + 1) * K0) + Real.exp A * Real.exp (1 / 4 * c ^ 2 + c * L) * G :=
    (mul_le_mul_of_nonneg_left sT (h0 p)).trans (lo.trans up)
  set E := Real.exp ((1 - η / 2) * L) with hE
  have e1 : T ^ (N + 1) ≤ E * T := by
    rw [hTdef, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have : ((N + 1 : ℕ) : ℝ) * (η * L) = L := by
      rw [hη]; push_cast; field_simp
    rw [this]
    nlinarith
  have e2 : Real.exp (1 / 4 * c ^ 2 + c * L) = Real.exp (c ^ 2 / 4) * (E * T) := by
    rw [hTdef, hE, ← Real.exp_add, ← Real.exp_add, hc]
    congr 1
    ring
  refine le_of_mul_le_mul_right (main.trans ?_) T0
  calc 2 * C * (T ^ (N + 1) * K0) + Real.exp A * Real.exp (1 / 4 * c ^ 2 + c * L) * G
      ≤ 2 * C * (E * T * K0) + Real.exp A * Real.exp (1 / 4 * c ^ 2 + c * L) * G := by gcongr
    _ = _ := by rw [e2]; ring

end ArtinGaloisProofs.LuoRudnickSarnakBound₂
