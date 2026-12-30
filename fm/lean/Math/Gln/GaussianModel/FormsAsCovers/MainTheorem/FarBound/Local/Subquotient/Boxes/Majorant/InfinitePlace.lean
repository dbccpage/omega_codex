import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.NegligibleTails
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.HalfBallUnits

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Real MeasureTheory Grand Grand.𝔸 Filter Set FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch
open Grand.Entry (sum_le_of_apart exists_abs_integral_le)
open Grand.BallForms (gauss)
open Matrix hiding vec exp_neg

variable {n : ℕ}

def Halves (k : ℕ) (B : ℝ) (c : Chain n) : Prop := ∃ s, ∀ φ : Test (Fin n) ℝ, φ 0 = 0 → c.upto s φ ≤ φ.gauge k * B ∧ c.mirror.upto (-s) φ ≤ φ.gauge k * B

variable (n) in
theorem exists_mass_le (R : ℝ) : ∃ C ≥ 0, ∀ ⦃b : BlurredBall n n⦄ ⦃δ u : ℝ⦄, Shaped R b.toBallForms → δ ∈ Ioc 0 1 → (∀ v i, δ * v i ^ 2 ≤ b.quad v) → u ≤ 0 →
    ∀ φ : Test (Fin n) ℝ, φ 0 = 0 → ∫ x, φ x ∂(b.flow u).measure ≤ C * φ.gauge (n + 4) * min 1 (exp u / δ) := by
  classical
  obtain ⟨A, A0, shape⟩ := exists_shaped n R
  obtain ⟨⟨C, C0, peetre⟩, D, D0, mean⟩ := And.intro (exists_peetre n (n + 2) A) (exists_abs_integral_le n 1)
  obtain ⟨E, E0, bell⟩ : ∃ E > 0, ∀ y ≥ (0 : ℝ), exp (-y ^ 2) ≤ E / (1 + y) ^ (n + 2) := by
    refine ⟨exp 2 * (n + 2).factorial, by positivity, fun y p => ?_⟩
    grw [le_div_iff₀ (by positivity), ← div_le_iff₀ (by positivity), mul_div_assoc, pow_div_factorial_le_exp _ (by positivity), ← exp_add]
    gcongr; linarith [sq_nonneg (y - 1)]
  refine ⟨D * A + C * E * (1 + A) ^ (n + 2) * (2 * (2 / 1 + 1) ^ n), by positivity, fun b δ u shaped ⟨δ0, δ1⟩ quad u0 φ zero => ?_⟩
  obtain ⟨trace, proper⟩ := shape _ shaped
  have S0 := φ.seminorm_nonneg (n + 4); have L1 : (1 : ℝ) ≤ φ.level := mod_cast φ.level_pos; have small := exp_le_one_iff.2 u0
  have spread : √(b.flow u).q'.trace ≤ exp u * A := by
    change √(exp (2 * u) • b.q').trace ≤ _
    grw [trace_smul, smul_eq_mul, sqrt_mul (exp_pos _).le, ← exp_half, trace]; simp
  let p (t : Fin n → ℚ) : Fin n → ℝ := (φ.level : ℝ) • fun i => (t i : ℝ)
  have long {t} (m : b.fin t ∈ lattice (Fin n) (φ.level : ℚ)⁻¹) (ne : t ≠ 0) : ∃ i, 1 ≤ ‖p t i‖ := by
    obtain ⟨a, rfl⟩ := b.fin_mem_lattice.1 m
    exact (Function.ne_iff.1 ne).imp fun i h => by simpa [p] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs (z := a i) (by simpa using h))
  have first : (b.flow u).m (fun i => (0 : Fin n → ℚ) i) (fun x => φ (vec x (b.fin 0))) ≤ D * A * φ.gauge (n + 4) * min 1 (exp u / δ) := by
    refine le_trans (b := |∫ v, φ.slice 0 v ∂gauss (b.flow u).q'|) (by simp [BallForms.m, BallForms.quad, ← Pi.zero_def, Test.slice_apply, le_abs_self])
      ((mean (b.flow u).q'_nonneg S0 fun v => ?_).trans ?_)
    · simpa [zero] using convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := φ.slice 0) (C := φ.seminorm (n + 4)) (x := 0) (y := v) (fun _ _ => (φ.slice 0).differentiableAt)
        (fun u _ => by
          grw [← φ.size_le_seminorm _ 0, ← Schwartz.le_size (j := 1) _ (by omega) u, norm_iteratedFDeriv_one]
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))) trivial trivial
    grw [spread, ← φ.seminorm_le_gauge, ← le_min small (le_div_self (exp_pos u).le δ0 δ1)]; exact le_of_eq (by ring)
  have other {t} (m : b.fin t ∈ lattice (Fin n) (φ.level : ℚ)⁻¹) (ne : t ≠ 0) : (b.flow u).m (fun i => t i) (fun x => φ (vec x (b.fin t))) ≤
      C * E * (1 + A) ^ (n + 2) * φ.gauge (n + 4) * min 1 (exp u / δ) * ((1 + ‖p t - 0‖) ^ (n + 2))⁻¹ := by
    obtain ⟨i, one⟩ := long m ne
    have big : δ / φ.level ^ 2 ≤ b.quad fun i => t i := le_trans ((div_le_iff₀ (by positivity)).2 ((le_mul_of_one_le_right δ0.le (one_le_pow₀ (n := 2) one)).trans_eq
      (by rw [norm_eq_abs, sq_abs]; dsimp [p]; ring))) (quad _ i)
    have Q0 := big.trans_lt' (by positivity : (0 : ℝ) < _)
    have decay : exp (-(exp (-u) * b.quad fun i => t i)) ≤ φ.level ^ 2 * min 1 (exp u / δ) := by
      rw [mul_min_of_nonneg _ _ (by positivity), Real.exp_neg]
      exact le_min (by grw [← L1, ← Q0]; simp) (by grw [← big, ← (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (_ * _)), Real.exp_neg]; exact le_of_eq (by field_simp))
    have weight : exp (-π * (b.flow u).quad fun i => t i) ≤ exp (-√(b.quad fun i => t i) ^ 2) * exp (-(exp (-u) * b.quad fun i => t i)) := by
      rw [← exp_add, sq_sqrt Q0.le, exp_le_exp, show (b.flow u).quad _ = exp (-2 * u) * b.quad fun i => t i by simp [BallForms.quad, BlurredBall.flow, BallForms.flow, smul_mulVec]]
      have : 1 + exp (-u) ≤ π * exp (-2 * u) := by grw [← two_le_pi, two_mul, ← exp_zero]; gcongr <;> linarith
      linarith [mul_le_mul_of_nonneg_right this Q0.le]
    have size : 1 + ‖p t - 0‖ ≤ φ.level * (1 + A) * (1 + √(b.quad fun i => t i)) * (1 + ‖b.pos fun i => t i‖) := by
      grw [sub_zero, norm_smul, Real.norm_natCast, proper, add_le_add_left L1, ← sub_nonneg]; ring_nf; positivity
    grw [BallForms.m, le_of_abs_le (peetre (f := fun v => φ (vec v (b.fin t))) (b.flow u).q'_nonneg (spread.trans (mul_le_of_le_one_left A0.le small))
      (fun v => le_trans (by rw [real_vec]; gcongr <;> simp) (φ.le_seminorm (n + 4) (vec v (b.fin t)))) _),
      show (b.flow u).pos = b.pos from rfl, weight, decay, bell _ (sqrt_nonneg _), Test.gauge, size]
    simp only [mul_pow]; exact le_of_eq (by field_simp; ring)
  refine le_of_tendsto ((b.flow u).hasSum_integral φ) ((eventually_ge_atTop {0}).mono fun s l => ?_)
  have sum := sum_le_of_apart (s := {t ∈ s.erase 0 | b.fin t ∈ lattice (Fin n) (φ.level : ℚ)⁻¹}) (p := p) (d := n) 0 (by simp) one_pos fun t h t' h' ne => by
    obtain ⟨i, l⟩ := long (t := t - t') (by simpa using sub_mem (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h').2) (sub_ne_zero.2 ne)
    exact le_trans (by simpa [p, mul_sub] using l) (norm_le_pi_norm _ i)
  have := φ.gauge_nonneg (n + 4)
  rw [← Finset.add_sum_erase s _ (Finset.singleton_subset_iff.1 l), ← Finset.sum_filter_of_ne (p := fun t => b.fin t ∈ lattice (Fin n) (φ.level : ℚ)⁻¹)]
  · refine (add_le_add first (Finset.sum_le_sum fun t m => other (Finset.mem_filter.1 m).2 (Finset.ne_of_mem_erase (Finset.mem_filter.1 m).1))).trans ?_
    grw [← Finset.mul_sum, sum]; exact le_of_eq (by ring)
  exact fun t _ => not_imp_comm.1 fun m => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => by_contra fun z => m (by simpa using! φ.hasLevel.support z)))

variable (n) in
theorem exists_upto_le (R : ℝ) : ∃ C ≥ 0, ∀ ⦃c : Chain n⦄ ⦃b : BlurredBall n n⦄ ⦃δ t : ℝ⦄, c.IsSmoothedChain b → Shaped R (b.flow (t / c.z)).toBallForms → δ ∈ Ioc 0 1 →
    (∀ y i, δ * y i ^ 2 ≤ y ⬝ᵥ (b.flow (t / c.z)).block *ᵥ y) → ∀ φ : Test (Fin n) ℝ, φ 0 = 0 → c.upto (c.radius 1 t) φ ≤ φ.gauge (n + 4) * (C * (c.z * (1 - log δ))) := by
  obtain ⟨C, C0, h⟩ := exists_mass_le n R
  refine ⟨C, C0, fun c b δ t hb shaped mem quad φ zero => ?_⟩
  have z := hb.z_pos; have := φ.gauge_nonneg (n + 4)
  have all t : t ∈ c.times 1 := Tube.mem_times_of_pos z 1 t
  have le {r} (l : r ≤ t) : c.mass 1 r φ ≤ C * φ.gauge (n + 4) * min 1 (exp ((r - t) / c.z) / δ) := by
    refine le_of_eq_of_le ?_ (h shaped mem (fun v i => by simpa [BallForms.block, BallForms.quad, fromBlocks_mulVec] using quad (Sum.elim v 0) (.inl i))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) z.le) φ zero)
    rw [c.mass_apply, hb.measure_eq, Chain.SmoothedBallAction.flow_flow]; ring_nf
  have early : t + c.z * log δ ≤ t := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos z.le (log_nonpos mem.1.le mem.2))
  have int t : IntegrableOn (c.mass 1 · φ) (Iic t) := by simpa [zero] using c.integrableOn_Iic 1 (all t) φ
  have first := setIntegral_mono_on (int (t + c.z * log δ)) ((integrableOn_exp_mul_Iic (inv_pos.2 z) _).const_mul (C * φ.gauge (n + 4) / exp (c.z⁻¹ * (t + c.z * log δ))))
    measurableSet_Iic fun r l => (le (le_trans l early)).trans (by
      grw [min_le_right, mul_add, inv_mul_cancel_left₀ z.ne', exp_add, exp_log mem.1, sub_div, exp_sub]; exact le_of_eq (by field_simp))
  have second := setIntegral_mono_on ((int t).mono_set (Ioc_subset_Iic_self (a := t + c.z * log δ))) (integrableOn_const (C := C * φ.gauge (n + 4)) (by simp)) measurableSet_Ioc
    fun r l => (le l.2).trans (by grw [min_le_left, mul_one])
  rw [integral_const_mul, integral_exp_mul_Iic (inv_pos.2 z), div_inv_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (exp_ne_zero _)] at first
  rw [setIntegral_const, volume_real_Ioc_of_le early, ← intervalIntegral.integral_of_le early, ← intervalIntegral.integral_Iic_sub_Iic (int _) (int _), smul_eq_mul] at second
  simp only [← c.before_eq_upto 1 (all t), Chain.before, zero, sub_zero]; linarith

variable (K : Complexify n 1)

theorem exists_block (i j) : ∃ f : Point 1 → ℝ, Continuous f ∧ ∀ ⦃F x⦄, Represents K F x → F.block i j = f x := by
  have form {q : BallForms n n → Matrix (Fin n) (Fin n) ℝ} (h : ∀ F, (q F).PosSemidef) (g : _ → Point 1 → ℝ) (c : ∀ v, Continuous (g v))
      (e : ∀ F x, Represents K F x → ∀ v, v ⬝ᵥ q F *ᵥ v = g v x) (i j) : ∃ f : Point 1 → ℝ, Continuous f ∧ ∀ ⦃F x⦄, Represents K F x → q F i j = f x :=
    ⟨fun x => (g (Pi.single i 1 + Pi.single j 1) x - g (Pi.single i 1 - Pi.single j 1) x) / 4, ((c _).sub (c _)).div_const _, fun F x r => by
      simp [← e F x r, mulVec_add, mulVec_sub, show q F j i = q F i j from (h F).1.apply i j]; ring⟩
  have pos i j : ∃ f : Point 1 → ℝ, Continuous f ∧ ∀ ⦃F x⦄, Represents K F x → F.g i j = f x := ⟨fun x => K.e.symm.toContinuousLinearEquiv (of x.1 *ᵥ K.e (Pi.single j 1)) i,
    (continuous_apply i).comp (ContinuousLinearEquiv.continuous _ |>.comp (.matrix_mulVec continuous_fst continuous_const)), fun F x h => by simp [← h.pos]⟩
  obtain i | i := i <;> obtain j | j := j
  · exact form (·.q_nonneg) (fun v x => ‖x.2.2 ⬝ᵥ K.e v‖ ^ 2) (by fun_prop) (fun _ _ h => h.quad) i j
  · exact pos j i
  · obtain ⟨f, c, e⟩ := pos i j; exact ⟨-f, c.neg, fun _ _ h => congrArg Neg.neg (e h)⟩
  have : Continuous K.e.symm := K.e.symm.toLinearMap.continuous_of_finiteDimensional
  exact form (·.q'_nonneg) (fun v x => (v ⬝ᵥ K.e.symm x.2.1) ^ 2 + (v ⬝ᵥ K.e.symm (Complex.I • x.2.1)) ^ 2) (by fun_prop) (fun _ _ h => h.blur) i j

theorem eventually_coercive (i) : ∀ᶠ W : ℝ in atTop, ∀ ⦃F x⦄ ⦃r : ℝ⦄, Represents K F x → ‖x.2.1 0‖ = 1 → r ∈ Icc 0 1 → r ≤ ‖x.2.2 0‖ → ∀ y, r ^ 2 * y i ^ 2 ≤ W * (y ⬝ᵥ F.block *ᵥ y) := by
  have split (F : BallForms n n) y : y ⬝ᵥ F.block *ᵥ y = F.quad (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ F.q' *ᵥ (y ∘ .inr) := by
    rw [BallForms.block, fromBlocks_mulVec, ← Sum.elim_comp_inl_inr y, sumElim_dotProduct_sumElim]
    simp [BallForms.quad, neg_mulVec, dotProduct_mulVec _ F.gᵀ, vecMul_transpose, dotProduct_comm (F.g *ᵥ _), add_assoc]
  obtain i | i := i
  · obtain ⟨C, C0, le⟩ := K.e.symm.toLinearMap.toContinuousLinearMap.bound
    refine (eventually_ge_atTop (C ^ 2)).mono fun W big F x r h _ ⟨r0, _⟩ l y => ?_
    have : |y (.inl i)| ≤ C * ‖K.e (y ∘ .inl) 0‖ := (norm_le_pi_norm (y ∘ .inl) i).trans (by simpa [Pi.norm_def (K.e _)] using le (K.e (y ∘ .inl)))
    grw [split, h.quad, h.blur, ← big, ← sq_abs (y _), this, l, ← le_add_of_nonneg_right (a := ‖_‖ ^ 2) (by positivity)]; exact le_of_eq (by simp [dotProduct]; ring)
  refine (eventually_ge_atTop (‖K.e (Pi.single i 1) 0‖ ^ 2)).mono fun W big F x r h one ⟨r0, r1⟩ _ y => ?_
  obtain ⟨w, e⟩ : ∃ w, K.e (Pi.single i 1) 0 = w * x.2.1 0 := ⟨_, (div_mul_cancel₀ _ fun e => by simp [e] at one).symm⟩
  have basis : Pi.single i 1 = w.re • K.e.symm x.2.1 + w.im • K.e.symm (Complex.I • x.2.1) := K.e.injective (funext (Fin.forall_fin_one.2 (by
    simp only [map_add, map_smul, K.e.apply_symm_apply, e]; simp [← mul_assoc, ← add_mul])))
  have := congr((y ∘ .inr) ⬝ᵥ $basis)
  simp only [dotProduct_single, dotProduct_add, dotProduct_smul, mul_one, Function.comp_apply, smul_eq_mul] at this
  grw [split, h.quad, h.blur, ← big, ← sq_nonneg ‖x.2.2 ⬝ᵥ _‖, r1, this, e, norm_mul, one, mul_one, Complex.sq_norm, Complex.normSq_apply]
  linarith [sq_nonneg (w.im * ((y ∘ .inr) ⬝ᵥ K.e.symm x.2.1) - w.re * ((y ∘ .inr) ⬝ᵥ K.e.symm (Complex.I • x.2.1)))]

theorem coercive_inv {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ} {R δ : ℝ} (inv : Bᵀ * A = 1) (le : ∀ i j, |A i j| ≤ R) (δ0 : 0 ≤ δ)
    (h : ∀ y i, (Fintype.card ι * R) ^ 2 * δ * y i ^ 2 ≤ y ⬝ᵥ A *ᵥ y) (y i) : δ * y i ^ 2 ≤ y ⬝ᵥ B *ᵥ y := by
  have e : A *ᵥ Bᵀ *ᵥ y = y := by rw [mulVec_mulVec, mul_eq_one_comm.1 inv, one_mulVec]
  obtain ⟨j, top⟩ := have : Nonempty ι := ⟨i⟩; Finite.exists_max fun j => |(Bᵀ *ᵥ y) j|
  have : |y i| ≤ Fintype.card ι • (R * |(Bᵀ *ᵥ y) j|) := (congrArg (|· i|) e).ge.trans ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    (abs_mul ..).trans_le (mul_le_mul (le i k) (top k) (abs_nonneg _) ((abs_nonneg _).trans (le i i)))))
  have key := h (Bᵀ *ᵥ y) j
  rw [e] at key
  grw [dotProduct_mulVec, ← mulVec_transpose, ← key, ← sq_abs (y i), this]; exact le_of_eq (by simp [mul_pow]; ring)

theorem exists_blurred : ∃ C ≥ 0, ∀ ⦃c : Chain n⦄ ⦃b : BlurredBall n n⦄ ⦃x⦄, c.IsSmoothedChain b → Represents K b.toBallForms x → ‖x.1 0 0‖ ∈ Icc (1 / 2) 2 → Scales.height x ≤ ‖x.1 0 0‖ →
    Halves (n + 4) (C * (c.z + c.z * log (‖x.1 0 0‖ / Scales.height x))) c := by
  choose f cont block using exists_block K
  have matrix : Continuous fun x => of (f · · x) := continuous_matrix cont
  have bounded {g : Point 1 → ℝ} (c : Continuous g) : ∀ᶠ R in atTop, ∀ x, ‖x‖ ≤ 2 → |g x| ≤ R := let ⟨C, l⟩ := (isCompact_closedBall 0 2).exists_bound_of_continuousOn c.continuousOn
    (eventually_ge_atTop C).mono fun _ k x m => (l x (mem_closedBall_zero_iff.2 m)).trans k
  obtain ⟨R, entries⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (bounded (cont i j)).and (bounded ((matrix.matrix_adjugate.matrix_elem i j).const_mul 16))).exists
  obtain ⟨W, W1, coercive⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 (eventually_coercive K))).exists
  obtain ⟨D, D1, large⟩ := exists_ge_ge 1 ((Fintype.card (Fin n ⊕ Fin n) * R) ^ 2)
  obtain ⟨C, C0, half⟩ := exists_upto_le n R
  have E0 : 0 ≤ log (4 * W * D) := log_nonneg (by grw [← W1, ← D1]; simp)
  refine ⟨4 * C * (2 + log (4 * W * D)), by positivity, fun c b x hb h ⟨lo, hi⟩ deep => ?_⟩
  obtain ⟨ρ0, length⟩ := Pole.length_eq hb h
  have z := hb.z_pos; have p0 := norm_pos_iff.2 (left_ne_zero_of_mul (norm_pos_iff.1 ρ0)); have x0 : 0 < ‖x.1 0 0‖ := by positivity
  obtain ⟨t, time⟩ : ∃ t, exp (t / c.z) = ‖x.2.1 0‖⁻¹ := ⟨log ‖x.2.1 0‖⁻¹ * c.z, by rw [mul_div_cancel_right₀ _ z.ne', exp_log (inv_pos.2 p0)]⟩
  obtain ⟨y, rep, one, height, small⟩ : ∃ y, Represents K (b.flow (t / c.z)).toBallForms y ∧ ‖y.2.1 0‖ = 1 ∧ ‖y.2.2 0‖ = Scales.height x ∧ ‖y.1 0 0‖ ≤ 2 :=
    ⟨_, h.flow _, by simp [rescale, time, p0.ne'], by rw [Real.exp_neg, time]; simp [rescale], hi⟩
  have ball : ‖y‖ ≤ 2 := by simp [norm_prod_le_iff, pi_norm_le_iff_of_nonneg, one, small, height.trans_le (deep.trans hi)]
  replace entries i j := (entries i j).imp (· y ball) (· y ball)
  simp only [← block _ _ rep] at entries
  obtain ⟨b', hb', -, inv⟩ := hb.exists_mirror
  have z' := hb'.z_pos; have ratio : c.mirror.z ≤ 4 * c.z := by grw [← length, ← lo, ← ρ0]; linarith
  have det : 1 / 16 ≤ b.block.det := le_of_eq_of_le (by norm_num) ((le_sqrt' (x := 1 / 4) (by simp)).1 (le_of_mul_le_mul_left (by
    linarith [(div_le_iff₀ (sqrt_pos.2 hb.det_pos)).1 (hb.mirror_z ▸ ratio)]) z))
  have dual i j : |(b'.flow (c.flip 1 t / c.mirror.z)).blockᵀ i j| ≤ R := by
    grw [← inv_eq_left_inv (inv t), inv_def, Ring.inverse_eq_inv, Chain.SmoothedBallAction.det_flow, Matrix.smul_apply, smul_eq_mul, ← (entries i j).2, abs_mul, abs_mul, abs_inv, abs_of_pos hb.det_pos, ← det]
    norm_num; rfl
  have r1 : Scales.height x / ‖x.1 0 0‖ ≤ 1 := div_le_one_of_le₀ deep x0.le
  have mem : (Scales.height x / ‖x.1 0 0‖) ^ 2 / (4 * W * D) ∈ Ioc 0 1 := ⟨by positivity, by grw [r1, ← W1, ← D1]; norm_num⟩
  have key {a} (l : a ≤ D) v i : a * ((Scales.height x / ‖x.1 0 0‖) ^ 2 / (4 * W * D)) * v i ^ 2 ≤ v ⬝ᵥ (b.flow (t / c.z)).block *ᵥ v := by
    grw [l, ← (div_le_iff₀' (by positivity)).2 (coercive i (r := Scales.height x / ‖x.1 0 0‖ / 2) rep one ⟨by positivity, by linarith⟩ (by grw [← lo, height]; simp) v)]
    exact le_of_eq (by field_simp; ring)
  have L0 := log_nonneg ((one_le_div ρ0).2 deep)
  have final {z} (l : z ≤ 4 * c.z) : C * (z * (1 - log ((Scales.height x / ‖x.1 0 0‖) ^ 2 / (4 * W * D)))) ≤
      4 * C * (2 + log (4 * W * D)) * (c.z + c.z * log (‖x.1 0 0‖ / Scales.height x)) := by
    rw [log_div (by positivity) (by positivity), log_pow, ← inv_div, log_inv, show ∀ a b : ℝ, 1 - ((2 : ℕ) * -a - b) = 1 + 2 * a + b from fun _ _ => by push_cast; ring]
    generalize log (4 * W * D) = a, log (‖x.1 0 0‖ / Scales.height x) = b at E0 L0
    grw [l, ← sub_nonneg]; ring_nf; positivity
  refine ⟨c.radius 1 t, fun φ zero => ⟨(half hb ⟨_, inv t, fun i j => ⟨(entries i j).1, dual i j⟩⟩ mem (by simpa using key D1) φ zero).trans
    (mul_le_mul_of_nonneg_left (final (by linarith)) (φ.gauge_nonneg _)), ?_⟩⟩
  rw [← (hb'.atomic (-c.radius 1 t)).radius_time (M := 1)]
  exact (half hb' ⟨(b.flow (t / c.z)).blockᵀ, by simpa using congrArg transpose (inv t), fun i j => ⟨dual j i, (entries j i).1⟩⟩ mem
    (coercive_inv (inv t) (entries · · |>.1) mem.1.le (key large)) φ zero).trans (mul_le_mul_of_nonneg_left (final ratio) (φ.gauge_nonneg _))

end FormsAsCovers.Summit.Far.Boxes
