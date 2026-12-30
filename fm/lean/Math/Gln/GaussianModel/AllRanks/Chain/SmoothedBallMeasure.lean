import Gln.GaussianModel.AllRanks.Chain.SharpLeg

noncomputable section

namespace Grand.Chain.SmoothedBallAction

open MeasureTheory Filter Topology 𝔸 Set Real BallForms
open Matrix hiding vec

variable {n j j' : ℕ} (b : BlurredBall n j) {b' : BlurredBall n j'} {q : Matrix (Fin n) (Fin n) ℝ}

@[simp] theorem flow_zero : b.flow 0 = b := by ext <;> simp [BlurredBall.flow, flow]

theorem flow_flow (a a' : ℝ) : (b.flow a).flow a' = b.flow (a' + a) := by
  ext : 1 <;> simp only [BlurredBall.flow, flow, smul_smul, ← exp_add, mul_add]

theorem gauss_flow (a) : gauss (b.flow a).q' = (gauss b.q').map (exp a • ·) := by rw [map_smul_gauss b.q'_nonneg, ← exp_nat_mul]; rfl

theorem quad_flow (a t) : (b.flow a).quad t = exp (-2 * a) * b.quad t := by simp [quad, BlurredBall.flow, flow, smul_mulVec]

theorem quad_cast_zero : (b.quad fun i => ((0 : Fin j → ℚ) i : ℝ)) = 0 := by simp [quad]

theorem pos_cast_zero : (b.pos fun i => ((0 : Fin j → ℚ) i : ℝ)) = 0 := by simp [← Pi.zero_def]

theorem gauss_inj {r} (h : q.PosSemidef) (k : r.PosSemidef) (e : gauss q = gauss r) : q = r := eq_of_form_eq h.1 k.1 fun t => by
  have := charFun_gauss h (WithLp.toLp 2 fun i => (t i : ℝ))
  rw [e, charFun_gauss k, Complex.ofReal_inj] at this
  simpa using this.symm

def term (φ : Test (Fin n) ℝ) (a : ℝ) (t : Fin j → ℚ) (v : Euc (Fin n)) : ℝ :=
  exp (-π * (exp (-2 * a) * b.quad fun i => t i)) * φ (vec (b.pos (fun i => t i) + exp a • v) (b.fin t))

theorem hasSum_term (φ a) : HasSum (fun t => ∫ v, term b φ a t v ∂gauss b.q') (∫ x, φ x ∂(b.flow a).measure) :=
  ((b.flow a).hasSum_integral φ).congr_fun fun t => by
    rw [m, gauss_flow, quad_flow, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_const_mul]; rfl

theorem continuous_flow (φ : Test (Fin n) ℝ) : Continuous fun a => ∫ x, φ x ∂(b.flow a).measure := continuous_iff_continuousAt.2 fun a => by
  obtain ⟨A, g, p⟩ : ∃ A, a < A ∧ 0 ≤ A := ((eventually_gt_atTop a).and (eventually_ge_atTop 0)).exists
  obtain ⟨k, D, s, d, h⟩ := b.exists_summable_bound φ (mul_pos pi_pos (exp_pos (-2 * A)))
  have le {a} (l : a ∈ Iic A) (t v) : ‖term b φ a t v‖ ≤ D t * (exp A ^ k * (1 + ‖v‖) ^ k) := by
    refine le_trans ?_ ((h t (exp a • v)).trans ?_)
    · have := b.zero_le_quad fun i => t i
      rw [term, norm_mul, norm_of_nonneg (exp_pos _).le]; simp only [neg_mul, mul_assoc]; gcongr; exact l
    · have := d t
      rw [← mul_pow, norm_smul, norm_of_nonneg (exp_pos _).le, mul_one_add]; gcongr; exacts [one_le_exp p, l]
  have i := (integrable_moment b.q' k).const_mul (exp A ^ k)
  simp only [← (hasSum_term b φ _).tsum_eq]
  refine (continuousOn_tsum (fun t => ?_) (s.mul_right _) fun t a l =>
    (norm_integral_le_of_norm_le (i.const_mul _) (.of_forall (le l t))).trans (integral_const_mul ..).le).continuousAt (Iic_mem_nhds g)
  exact continuousOn_of_dominated (fun _ _ => Continuous.aestronglyMeasurable (by unfold term; fun_prop)) (fun a l => .of_forall (le l t)) (i.const_mul _)
    (.of_forall fun _ => Continuous.continuousOn (by unfold term; fun_prop))

theorem exists_early : ∃ β : Test (Fin n) ℝ, β 0 = 1 ∧ ∃ C, ∀ a ≤ 0, ‖(∫ x, β x ∂(b.flow a).measure) - 1‖ ≤ exp (2 * a) * C := by
  obtain ⟨C, c, low⟩ := b.exists_sq_le
  obtain ⟨M, big⟩ := exists_nat_gt (4 * C + 1)
  have m0 : M ≠ 0 := by rintro rfl; simp at big; linarith
  obtain ⟨K, o, β, B⟩ := exists_bump_nhds (box_mem_nhds (ι := Fin n) one_pos (q := M) (mod_cast m0))
  obtain ⟨r, r0, L, -, sub⟩ := exists_box_subset o
  obtain ⟨k, D, s, d, h⟩ := b.exists_summable_bound β (β := π - 1) (by linarith [pi_gt_three])
  refine ⟨β, B.3 (mem_of_mem_nhds o), _, fun a l => ((hasSum_term b β a).sub (hasSum_ite_eq 0 1)).norm_le_of_bounded
    (((s.hasSum.mul_right (∫ v, (1 + ‖v‖) ^ (k + 2) ∂gauss b.q')).add (hasSum_ite_eq 0 (r⁻¹ ^ 2 * ∫ v, (1 + ‖v‖) ^ 2 ∂gauss b.q'))).mul_left _) fun t => ?_⟩
  have e2 : exp (2 * a) = exp a ^ 2 := exp_nat_mul a 2
  have nm (v : Euc (Fin n)) : ‖exp a • v‖ = exp a * ‖v‖ := by rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  have dt := d t
  split_ifs with z
  · have e (v) : term b β a t v = β (vec (exp a • v) 0) := by rw [z, term, quad_cast_zero, pos_cast_zero]; simp
    have : ‖∫ v, (β (vec (exp a • v) 0) - 1) ∂gauss b.q'‖ ≤ ∫ v, exp (2 * a) * (r⁻¹ ^ 2 * (1 + ‖v‖) ^ 2) ∂gauss b.q' := by
      refine norm_integral_le_of_norm_le (((integrable_moment _ 2).const_mul _).const_mul _) (.of_forall fun v => ?_)
      obtain w | w := le_total ‖exp a • v‖ r
      · rw [B.3 (sub (a := vec (exp a • v) 0) ⟨w, zero_mem _⟩), sub_self, norm_zero]; positivity
      rw [norm_sub_rev, norm_of_nonneg (sub_nonneg.2 (B.2 _)), e2, ← mul_pow, ← mul_pow]
      refine (sub_le_self _ (B.1 _)).trans (one_le_pow₀ ?_)
      rw [mul_left_comm, le_inv_mul_iff₀ r0]; linarith [nm v, exp_pos a]
    rw [integral_sub (.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun _ => β.norm_le_seminorm 0 _)) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at this
    simp only [e]; grw [this]; gcongr _ * ?_; exact le_add_of_nonneg_left (by positivity)
  rw [sub_zero, add_zero, ← integral_const_mul, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((integrable_moment _ _).const_mul _).const_mul _) (.of_forall fun v => ?_)
  by_cases i : vec (b.pos (fun i => t i) + exp a • v) (b.fin t) ∈ box 1 M; swap
  · rw [term, B.4 i, mul_zero, norm_zero]; positivity
  have long : (M : ℝ) ≤ ‖fun i => (t i : ℝ)‖ := by
    obtain ⟨m, rfl⟩ := b.fin_mem_lattice.1 i.2
    obtain ⟨i, z⟩ := Function.ne_iff.1 z
    refine le_trans ?_ (norm_le_pi_norm _ i)
    push_cast; rw [norm_mul, Real.norm_natCast]
    exact le_mul_of_one_le_right M.cast_nonneg (by rw [norm_eq_abs]; exact_mod_cast Int.one_le_abs (by simpa [m0] using z))
  have q0 := b.zero_le_quad fun i => t i
  have H := h t (exp a • v)
  have near : ‖b.pos fun i => t i‖ ≤ 1 + exp a * ‖v‖ := (norm_le_add_norm_add _ (exp a • v)).trans (add_le_add i.1 (nm v).le)
  have four : 4 ≤ (b.quad fun i => t i) + (1 + exp a * ‖v‖) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ c
    grw [← near, ← low, ← long]; nlinarith
  rw [term, norm_mul, norm_of_nonneg (exp_pos _).le]
  generalize (b.quad fun i => t i) = Q at q0 H four
  obtain ⟨x, x0, rfl⟩ : ∃ x ≥ 0, Q = exp (2 * a) * x := ⟨Q / exp (2 * a), by positivity, by field_simp⟩
  rw [neg_mul 2, exp_neg, inv_mul_cancel_left₀ (exp_pos _).ne']
  have one : 1 ≤ exp (2 * a) * (exp x * (1 + ‖v‖) ^ 2) := calc
    _ ≤ exp (2 * a) * (x + ‖v‖ ^ 2) := by rw [e2] at four q0 ⊢; nlinarith only [four, q0, sq_nonneg (1 - exp a * ‖v‖)]
    _ ≤ _ := by gcongr; grw [← add_one_le_exp]; nlinarith only [x0, norm_nonneg v, mul_nonneg x0 (norm_nonneg v), mul_nonneg x0 (sq_nonneg ‖v‖)]
  have H : exp (-(π - 1) * x) * ‖β (vec (b.pos (fun i => t i) + exp a • v) (b.fin t))‖ ≤ D t * (1 + ‖v‖) ^ k := by
    refine le_trans ?_ (H.trans ?_)
    · simp only [neg_mul]; gcongr; exacts [by linarith [pi_gt_three], mul_le_of_le_one_left x0 (exp_le_one_iff.2 (by linarith))]
    · rw [nm]; gcongr; exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 l)
  refine (le_mul_of_one_le_left (by positivity) one).trans ?_
  rw [show -(π - 1) * x = x + -π * x by ring, exp_add] at H
  linear_combination (exp (2 * a) * (1 + ‖v‖) ^ 2) * H

theorem measurable_flow : Measurable fun a => (b.flow a).measure := Measure.measurable_of_measurable_coe _ fun A m => by
  have f : Measurable (A.indicator (1 : (Fin n → 𝔸) → ENNReal)) := measurable_const.indicator m
  have c (t : Fin j → ℚ) : Continuous fun v => vec (b.pos (fun i => t i) + v) (b.fin t) := by fun_prop
  simp only [← lintegral_indicator_one m, BlurredBall.lintegral_measure _ f, gauss_flow, quad_flow]
  refine .tsum fun t => .mul (by fun_prop) ?_
  convert (f.comp ((c t).comp (continuous_fst.rexp.smul continuous_snd)).measurable).lintegral_prod_right' (ν := gauss b.q') using 2 with a
  exact lintegral_map (f.comp (c t).measurable) (measurable_const_smul (exp a))

theorem measure_apply {A} (m : MeasurableSet A) :
    b.measure A = ∑' t : Fin j → ℚ, .ofReal (exp (-π * b.quad fun i => t i)) * gauss b.q' {v | vec (b.pos (fun i => t i) + v) (b.fin t) ∈ A} := by
  rw [BlurredBall.measure, Measure.sum_apply _ m]
  exact tsum_congr fun t => by rw [Measure.smul_apply, Measure.map_apply (Continuous.measurable (by fun_prop)) m]; rfl

theorem measurableSet_slice {A : Set (Euc (Fin n))} (m : MeasurableSet A) (y) : MeasurableSet {x : Fin n → 𝔸 | real x ∈ A ∧ finite x = y} :=
  (continuous_real.measurable m).inter (isClosed_eq continuous_finite continuous_const).measurableSet

theorem measure_slice {A} (m : MeasurableSet A) (t) : b.measure {x | real x ∈ A ∧ finite x = b.fin t} =
    .ofReal (exp (-π * b.quad fun i => t i)) * (gauss b.q').map (b.pos (fun i => t i) + ·) A := by
  rw [measure_apply b (measurableSet_slice m _), tsum_eq_single t fun s e => by simp [b.injective_fin.ne e], Measure.map_apply (by fun_prop) m]; simp [preimage]

theorem exists_fin_eq {y} : (∃ t, b.fin t = y) ↔ b.measure {x | real x ∈ univ ∧ finite x = y} ≠ 0 := by
  refine ⟨fun ⟨t, e⟩ => ?_, not_imp_comm.1 fun h => ?_⟩
  · rw [← e, measure_slice b .univ, Measure.map_apply (by fun_prop) .univ]; simp [exp_pos]
  · rw [measure_apply b (measurableSet_slice .univ _)]; simp [not_exists.1 h]

theorem isClosed_zeroAtom (M) : IsClosed (zeroAtom n M) :=
  ((isClosed_eq continuous_real continuous_const).inter (isCompact_lattice.isClosed.preimage continuous_finite)).union (isClosed_eq continuous_finite continuous_const)

theorem measure_zeroAtom (z : b.q' ≠ 0) (M) : b.measure (zeroAtom n M) = 1 := by
  have := ProbabilityTheory.IsGaussian.nullSingletonClass (μ := gauss b.q') fun x e => z <| gauss_inj b.q'_nonneg .zero <| by
    have : ∫ v, v ∂gauss b.q' = 0 := ProbabilityTheory.integral_id_multivariateGaussian
    rw [e, integral_dirac] at this; rw [e, this, gauss_zero]
  rw [measure_apply b (isClosed_zeroAtom M).measurableSet, tsum_eq_single 0, quad_cast_zero]
  · simp [zeroAtom]
  exact fun t e => mul_eq_zero_of_right _ <| measure_mono_null (fun v a => eq_neg_of_add_eq_zero_right (a.resolve_right ((map_ne_zero_iff _ b.injective_fin).2 e)).1)
    (measure_singleton (-b.pos fun i => t i))

variable {b} in
theorem exists_atom_eq (e : b.measure = b'.measure) : b'.q' = b.q' ∧
    ∀ t, ∃ t', b'.fin t' = b.fin t ∧ (b'.pos fun i => t' i) = (b.pos fun i => t i) ∧ (b'.quad fun i => t' i) = b.quad fun i => t i := by
  have key {t t'} (f : b'.fin t' = b.fin t) : (b'.quad fun i => t' i) = (b.quad fun i => t i) ∧
      (gauss b'.q').map (b'.pos (fun i => t' i) + ·) = (gauss b.q').map (b.pos (fun i => t i) + ·) := by
    have h {A} (m : MeasurableSet A) := (measure_slice b' m t').symm.trans ((by rw [e, f] : _ = b.measure _).trans (measure_slice b m t))
    have q : (b'.quad fun i => t' i) = b.quad fun i => t i := by
      simpa [Measure.map_apply (measurable_const_add _) .univ, (exp_pos _).le] using h .univ
    exact ⟨q, Measure.ext fun A m => (ENNReal.mul_right_inj (by simp [exp_pos]) ENNReal.ofReal_ne_top).1 (q ▸ h m)⟩
  refine ⟨gauss_inj b'.q'_nonneg b.q'_nonneg ?_, fun t => ?_⟩
  · simpa only [pos_cast_zero, zero_add, Measure.map_id'] using (key (t := 0) (t' := 0) (by simp)).2
  obtain ⟨t', f⟩ := (exists_fin_eq b').2 (e ▸ (exists_fin_eq b).1 ⟨t, rfl⟩)
  have mean (q) (u : Euc (Fin n)) : ∫ v, v ∂(gauss q).map (u + ·) = u := by
    rw [integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const u) ProbabilityTheory.IsGaussian.integrable_fun_id]; simp [gauss]
  exact ⟨t', f, by rw [← mean b'.q' (b'.pos _), (key f).2, mean], (key f).1⟩

variable {b} in
theorem frame_eq (e : b.measure = b'.measure) (N) : (b.frame N).ball = (b'.frame N).ball := by
  let f {j} (b : BlurredBall n j) := b.fin.toAddMonoidHom.comp (b.ratCoord N)
  have inj {j} (b : BlurredBall n j) : Function.Injective (f b) := b.injective_fin.comp (b.injective_ratCoord N)
  have le {j j'} {b : BlurredBall n j} {b' : BlurredBall n j'} (e : b.measure = b'.measure) : (f b).range ≤ (f b').range := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨t, h, -⟩ := (exists_atom_eq e).2 (b.ratCoord N a)
    obtain ⟨a', rfl⟩ := b'.exists_ratCoord.2 (h ▸ b.exists_ratCoord.1 ⟨a, rfl⟩)
    exact ⟨a', h⟩
  let E := ((AddMonoidHom.ofInjective (inj b')).trans (.addSubgroupCongr ((le e.symm).antisymm (le e)))).trans (AddMonoidHom.ofInjective (inj b)).symm
  refine FramedBall.ball_eq_iff.2 ⟨(exists_atom_eq e).1, E, fun a => ?_⟩
  have h : b.fin (b.ratCoord N (E a)) = b'.fin (b'.ratCoord N a) := AddMonoidHom.apply_ofInjective_symm (inj b) _
  obtain ⟨t, k, p, q⟩ := (exists_atom_eq e.symm).2 (b'.ratCoord N a)
  obtain rfl := b.injective_fin (k.trans h.symm)
  rw [b.cast_ratCoord, b'.cast_ratCoord] at p q
  exact ⟨Prod.ext p ((b.inCell_ratCoord _).unique (h ▸ b'.inCell_ratCoord a)), q⟩

open MatrixOrder in
theorem mem_support (t : Fin j → ℚ) (v) : vec (b.pos (fun i => t i) + WithLp.toLp 2 (b.q' *ᵥ v)) (b.fin t) ∈ b.measure.support := by
  refine (nhds_basis_opens _).mem_measureSupport.2 fun U ⟨m, o⟩ => ?_
  rw [measure_apply b o.measurableSet]
  refine (ENNReal.le_tsum t).trans_lt' (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (exp_pos _)).ne' ?_)
  obtain ⟨A, e⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.1 b.q'_nonneg.nonneg
  have c := (toEuclideanLin A).continuous_of_finiteDimensional
  have o : IsOpen {v | vec (b.pos (fun i => t i) + v) (b.fin t) ∈ U} := o.preimage (by fun_prop)
  have ac : volume ≪ gauss (1 : Matrix (Fin n) (Fin n) ℝ) := gauss_one ▸ withDensity_absolutelyContinuous' (by fun_prop) (by simp [exp_pos])
  rw [show b.q' = A * 1 * Aᵀ by simpa using! e, ← map_gauss .one, Measure.map_apply c.measurable o.measurableSet]
  exact mt (ac ·) ((o.preimage c).measure_ne_zero _ ⟨WithLp.toLp 2 (star A *ᵥ v), by simpa [e] using m⟩)

end Grand.Chain.SmoothedBallAction
