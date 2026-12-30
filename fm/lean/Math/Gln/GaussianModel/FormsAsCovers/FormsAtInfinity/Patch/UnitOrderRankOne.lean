import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ZonalHarmonics
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ComplexPlanarChain

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.𝔸 Set
open Matrix hiding vec
open scoped SchwartzMap

theorem bell_sub_le (x y : ℝ) : ‖exp (-π * x ^ 2) - exp (-π * y ^ 2)‖ ≤ π * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => ((hasDerivAt_pow 2 t).const_mul (-π)).exp.hasDerivWithinAt)
    (fun t _ => by
      rw [norm_mul, norm_of_nonneg (exp_nonneg _), neg_mul, Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      grw [← add_one_le_exp]
      simp only [norm_eq_abs, abs_mul, abs_neg, abs_of_pos pi_pos, mul_comm _ π]
      gcongr; norm_num; nlinarith [sq_abs t, sq_nonneg (|t| - 1), two_le_pi, sq_nonneg t]) trivial trivial

theorem exists_blur_le (f : 𝓢(ℂ, ℝ)) (zero : ∫ b, f b = 0) : ∃ C > 0, ∀ v p : ℂ, p ≠ 0 →
    ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * f (v + ζ * p) ≤ C / ‖p‖ ^ 3 := by
  refine ⟨π * (∫ b, ‖b‖ ^ 1 * ‖f b‖) + 1, by positivity, fun v p ne => ?_⟩
  have pp := norm_pos_iff.2 ne
  let u := Circle.exp p.arg
  have hu : (‖p‖ : ℂ) * u = p := Complex.norm_mul_exp_arg_mul_I _
  have e : ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * f (v + ζ * p) = (‖p‖ ^ Module.finrank ℝ ℂ)⁻¹ • ∫ b, exp (-π * (‖b - v‖ / ‖p‖) ^ 2) * f b := by
    symm
    rw [← integral_add_left_eq_self _ v, ← Measure.integral_comp_smul_of_nonneg volume (hR := pp.le),
      ← (rotation u).measurePreserving.integral_comp (rotation u).toHomeomorph.measurableEmbedding]
    congr with ζ
    rw [show ‖p‖ • rotation u ζ = ζ * p by rw [rotation_apply, Complex.real_smul]; linear_combination ζ * hu]; simp [ne]
  have l : ∫ b, exp (-π * (‖b - v‖ / ‖p‖) ^ 2) * f b ≤ ∫ b, (exp (-π * (‖v‖ / ‖p‖) ^ 2) * f b + π / ‖p‖ * (‖b‖ ^ 1 * ‖f b‖)) :=
    integral_mono (f.integrable.bdd_mul (c := 1) (by fun_prop) (.of_forall fun b => by simp; positivity))
      ((f.integrable.const_mul _).add ((f.integrable_pow_mul _ 1).const_mul _)) fun b => by
        dsimp only
        rw [← sub_le_iff_le_add', ← sub_mul]
        refine (le_norm_self _).trans ?_
        grw [norm_mul, bell_sub_le, ← sub_div, norm_div, norm_sub_rev b, norm_eq_abs, abs_norm_sub_norm_le]
        exact le_of_eq (by simp; ring)
  rw [integral_add (f.integrable.const_mul _) ((f.integrable_pow_mul _ 1).const_mul _), integral_const_mul, integral_const_mul, zero] at l
  grw [e, smul_eq_mul, l, Complex.finrank_real_complex, ← le_add_of_nonneg_right zero_le_one]
  exact le_of_eq (by ring)

theorem exists_gauss_sum : ∃ C > 0, ∀ a > 0, ∀ s : Finset (Atom 1), 0 ∉ s → ∑ t ∈ s, exp (-π * (a * ‖(t 0 : ℂ)‖) ^ 2) ≤ C / a ^ 2 := by
  have one {s : Atom 1} (ne : s ≠ 0) : 1 ≤ ‖(s 0 : ℂ)‖ := by
    rw [Complex.norm_def, one_le_sqrt, ← GaussianInt.intCast_real_norm]
    exact_mod_cast GaussianInt.norm_pos.2 (by simpa [funext_iff] using ne)
  refine ⟨720 * exp 2 * 8, by positivity, fun a pa s no => ?_⟩
  have S := Entry.sum_le_of_apart (s := s) (p := fun t => a • (t 0 : ℂ)) (d := 2) 0 Complex.finrank_real_complex.le pa fun t _ t' _ ne => by
    simpa [← mul_sub, abs_of_pos pa, pa] using one (sub_ne_zero.2 ne)
  have := mul_le_mul_of_nonneg_left S (show 0 ≤ 720 * exp 2 / (1 + a / 2) ^ 2 by positivity)
  rw [Finset.mul_sum] at this
  refine (Finset.sum_le_sum fun t m => ?_).trans (this.trans_eq (by field_simp; ring))
  have l : a / 2 ≤ a * ‖(t 0 : ℂ)‖ := by nlinarith [one (ne_of_mem_of_not_mem m no)]
  rw [sub_zero, norm_smul_of_nonneg pa.le]
  generalize a * ‖(t 0 : ℂ)‖ = y at l
  have py : 0 < y := by linarith
  rw [le_mul_inv_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc _ ≤ exp (-π * y ^ 2) * (1 + y) ^ (2 + 2) * (1 + y) ^ 2 := by gcongr
    _ = 720 * (exp (-π * y ^ 2) * ((1 + y) ^ 6 / Nat.factorial 6)) := by norm_num [Nat.factorial]; ring
    _ ≤ _ := by
      grw [pow_div_factorial_le_exp _ (by positivity), ← exp_add]; gcongr; nlinarith [two_le_pi, sq_nonneg (y - 1), sq_nonneg y]

variable {n : ℕ} (K : Complexify n 1)

theorem exists_unit_le (F : 𝓢(Euc (Fin n), ℝ)) (at0 : F 0 = 0) (zero : ∫ v, F v = 0) : ∃ C > 0, ∀ {c : Chain n} {b : BlurredBall n n} {x},
    c.IsSmoothedChain b → Represents K b.toBallForms x → c.G (Test.cell F 0 1) ≤ C * (1 + (‖x.2.1 0 * x.2.2 0‖ ^ 2)⁻¹) * c.z := by
  classical
  let e := K.euc.trans (.funUnique (Fin 1) ℝ ℂ)
  obtain ⟨C₁, p₁, late⟩ := exists_blur_le (F.compCLMOfContinuousLinearEquiv ℝ e.symm) (by
    refine (e.symm.toHomeomorph.measurableEmbedding.integral_map (μ := volume) F).symm.trans ?_
    rw [ContinuousLinearEquiv.coe_toHomeomorph, Measure.isAddLeftInvariant_eq_smul (volume.map e.symm) volume]; simp [zero])
  obtain ⟨C₂, p₂, sum⟩ := exists_gauss_sum
  obtain ⟨C₃, p₃, early⟩ := Entry.exists_mean_sub_le F
  obtain ⟨L, pL, hL⟩ := K.euc.symm.toContinuousLinearMap.bound
  replace hL : ∀ v, ‖K.euc.symm v‖ ≤ L * ‖v‖ := hL
  obtain ⟨C, l₁, l₂, l₃⟩ := ((Filter.eventually_ge_atTop C₁).and ((Filter.eventually_ge_atTop (SchwartzMap.seminorm ℝ 0 0 F)).and
    (Filter.eventually_ge_atTop (C₃ * (2 * L))))).exists
  have pC := p₁.trans_le l₁
  refine ⟨2 * C * (1 + C₂), by positivity, fun {c b x} hb h => ?_⟩
  have z := hb.z_pos
  have pp : 0 < ‖x.2.1 0‖ := by simpa [funext_iff] using (h.tame hb).p_ne
  have pa : 0 < ‖x.2.2 0‖ := by simpa [alphaAt, atomVec, dotProduct] using (h.tame hb).alpha_ne 1 one_ne_zero
  have T := Entry.hasTotal_mass c 1 (φ := Test.cell F 0 1) (by simp [Test.integral_cell, zero])
  have key (r : ℝ) : c.mass 1 r (Test.cell F 0 1) ≤
      0 + C * (1 + C₂ / ‖x.2.1 0 * x.2.2 0‖ ^ 2) * exp (-|r - -(c.z * log ‖x.2.1 0‖)| / c.z) := by
    obtain ⟨s, es⟩ : ∃ s, s = exp (r / c.z) * ‖x.2.1 0‖ := ⟨_, rfl⟩
    have ps : 0 < s := by rw [es]; positivity
    have peak : exp ((r - -(c.z * log ‖x.2.1 0‖)) / c.z) = s := by rw [sub_neg_eq_add, add_div, mul_div_cancel_left₀ _ z.ne', exp_add, exp_log pp, es]
    let m (v : Euc (Fin n)) := ∫ u, F (v + u) ∂BallForms.gauss (b.flow (r / c.z)).q'
    have total {A B : ℝ} (pA : 0 ≤ A) (pB : 0 ≤ B) (hA : m 0 ≤ A) (hB : ∀ v, m v ≤ B) :
        c.mass 1 r (Test.cell F 0 1) ≤ A + C₂ / (‖x.2.1 0 * x.2.2 0‖ / s) ^ 2 * B := by
      have inj : Function.Injective fun (t : Atom 1) i => (K.f.symm t i : ℚ) := fun _ _ e => K.f.symm.injective (by simpa only [funext_iff, Int.cast_inj] using e)
      have S := (inj.hasSum_iff fun t no => ?_).2 ((b.flow (r / c.z)).hasSum_integral (Test.cell F 0 1))
      swap
      · refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => (Test.cell_apply _ _ one_ne_zero _).trans (ite_eq_right fun m => no ?_)))
        obtain ⟨a, rfl⟩ := b.fin_mem_lattice.1 (sub_zero (b.fin t) ▸ m)
        exact ⟨K.f a, by simp⟩
      replace S := S.congr_fun (g := fun t => exp (-π * (‖x.2.1 0 * x.2.2 0‖ / s * ‖(t 0 : ℂ)‖) ^ 2) * m (b.pos fun i => K.f.symm t i)) fun t => by
        simp only [Function.comp_apply, BallForms.m, Rat.cast_intCast, Chain.SmoothedBallAction.quad_flow, h.quad, K.comm]
        congr 1
        · congr 2
          simp [atomVec, dotProduct, es, Real.exp_neg, two_mul, exp_add]; field_simp
        refine integral_congr_ae (.of_forall fun v => .symm ((Test.cell_apply _ _ one_ne_zero _).trans (ite_eq_left ?_)))
        rw [sub_zero]; exact b.fin_mem_lattice.2 ⟨K.f.symm t, by simp⟩
      rw [c.mass_apply, hb.measure_eq]
      refine le_of_tendsto S ((Filter.eventually_ge_atTop {0}).mono fun t l => ?_)
      rw [← Finset.add_sum_erase t _ (Finset.singleton_subset_iff.1 l)]
      refine add_le_add (by simpa [← Pi.zero_def] using hA) ?_
      grw [← sum _ (by rw [norm_mul]; positivity) (t.erase 0) (by simp), Finset.sum_mul]; gcongr; exact hB _
    obtain l | l := le_total r (-(c.z * log ‖x.2.1 0‖))
    · have o : s ≤ 1 := peak ▸ exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) z.le)
      have tr : √b.q'.trace ≤ 2 * L * ‖x.2.1 0‖ := by
        have tr : b.q'.trace = ‖K.euc.symm x.2.1‖ ^ 2 + ‖K.euc.symm (Complex.I • x.2.1)‖ ^ 2 := by
          simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => .trans (by simp) ((h.blur (Pi.single i 1)).trans (by simp; rfl))
        grw [sqrt_le_left (by positivity), tr, hL, hL, norm_smul, Complex.norm_I, show ‖x.2.1‖ = ‖x.2.1 0‖ by simp [Pi.norm_def]]
        linarith [sq_nonneg (L * ‖x.2.1 0‖)]
      refine (total (A := C * s) (by positivity) pC.le ?_ fun v => (le_norm_self _).trans
        ((norm_integral_le_of_norm_le_const (.of_forall fun _ => (F.norm_le_seminorm ℝ _).trans l₂)).trans (by simp))).trans ?_
      · have := le_of_abs_le (early (Entry.blur_nonneg c r) zero_le_one)
        grw [← Entry.spread, spread_of hb, tr, at0, Entry.blur_of_blurred hb] at this
        grw [← l₃, es]
        exact le_of_eq_of_le (by simp [m]; rfl) (this.trans_eq (by ring))
      · grw [Entry.peak_of_le l, peak, div_pow, div_div_eq_mul_div, pow_le_of_le_one ps.le o two_ne_zero]; exact le_of_eq (by ring)
    have o : 1 ≤ s := peak ▸ one_le_exp (div_nonneg (sub_nonneg.2 l) z.le)
    have (v : Euc (Fin n)) : m v ≤ C / s ^ 3 := by
      have := late (e v) (exp (r / c.z) * x.2.1 0) (by simpa using pp)
      grw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_nonneg _), ← es, l₁] at this
      refine le_of_eq_of_le (.trans ?_ ((h.flow (r / c.z)).integral_blur (F := fun w => F (e.symm (e v + w 0))) (by fun_prop))) this
      exact integral_congr_ae (.of_forall fun u => congrArg F (e.eq_symm_apply.2 (map_add e v u)))
    refine (total (A := C / s) (by positivity) (by positivity) ((this 0).trans (by gcongr; exact le_self_pow₀ o (by simp))) this).trans_eq ?_
    rw [neg_div, abs_of_nonneg (sub_nonneg.2 l), Real.exp_neg, peak]; field_simp; ring
  have := (T.congr (fun _ => rfl) (by simp [Test.cell_apply, at0]) rfl).le_peak (Entry.hasTotal_integral (integrable_zero ..)) z key
  simp only [hb.tailPart_eq_zero, LinearMap.zero_apply, Pi.zero_apply, integral_zero, div_eq_mul_inv] at this
  linarith [show 0 ≤ C * c.z * (C₂ + (‖x.2.1 0 * x.2.2 0‖ ^ 2)⁻¹) by positivity]

end FormsAsCovers.Infinity.Patch
