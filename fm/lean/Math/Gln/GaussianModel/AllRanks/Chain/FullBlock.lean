import Gln.GaussianModel.AllRanks.Chain.Poisson
import Gln.GaussianModel.AllRanks.Chain.TimeIntegrals
import Gln.GaussianModel.AllRanks.TestFunctions.PartialIntegrals

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set Real
open Matrix hiding vec

variable {n : ℕ} {c : Chain n} {b : BlurredBall n n}

variable (n) in
theorem exists_bandLimited_test : ∃ ψ : Test (Fin n) ℝ, (∀ x, 0 ≤ ψ x) ∧ 0 < ψ 0 ∧ ∀ x ∉ box 2 1, Test.mirror ψ x = 0 := by
  obtain ⟨β, B⟩ := exists_bump_at (box_mem_nhds (ι := Fin n) one_pos one_ne_zero)
  have p := β.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) B.5 B.1 (x := 0) (by simp [B.3 rfl])
  refine ⟨(Test.mirror β).mul (Test.mirror β), fun _ => mul_self_nonneg _, by simpa using p.ne', fun x m => ?_⟩
  obtain ⟨γ, e, z⟩ : ∃ γ, Test.toComplex (Test.mirror β) = Test.transform γ ∧ ∀ x, γ x ≠ 0 → x ∈ box 1 1 :=
    ⟨_, Test.toComplex_mirror β, fun x => not_imp_comm.1 fun m => by simp [Test.reflect, B.4 m, B.4 (x := -x) (by simpa [box] using m)]⟩
  rw [Test.mirror_apply, show Test.toComplex _ = Test.transform (γ.conv γ) by rw [Test.transform_conv, ← e]; ext; simp, Test.transform_transform, Test.conv_apply,
    integral_eq_zero_of_ae (.of_forall fun y => by_contra fun o => m ?_), Complex.zero_re]
  have a := z _ (left_ne_zero_of_mul o)
  have b := z _ (right_ne_zero_of_mul o)
  exact ⟨by simpa [one_add_one_eq_two] using norm_add_le_of_le a.1 b.1, by simpa using add_mem a.2 b.2⟩

theorem exists_wide : ∃ ψ φ : Test (Fin n) ℝ, (∀ x, 0 ≤ ψ x) ∧ 0 < ψ 0 ∧
    ∀ D : ℝ, 1 ≤ D → ∃ θ : Test (Fin n) ℝ, (∀ u y, θ (vec u y) = ψ (vec (D⁻¹ • u) y)) ∧ ∀ ξ, 0 ≤ Test.mirror (D ^ n • φ - θ) ξ := by
  obtain ⟨ψ, p, o, z⟩ := exists_bandLimited_test n
  obtain ⟨β, B⟩ := exists_bump (isCompact_box (ι := Fin n) 2 1) isOpen_univ (subset_univ _)
  refine ⟨ψ, (Test.mirror ψ).seminorm 0 • Test.mirror β, p, o, fun D l => ?_⟩
  have d : 0 < D := one_pos.trans_le l
  let a : 𝔸ˣ := .mkOfMulEqOne (D, 1) (D⁻¹, 1) (by simp [d.ne'])
  have i : inorm a ^ n = D ^ n := by
    have := absDet_scalar (ι := Fin n) a
    rw [show GeneralLinearGroup.scalar (Fin n) a = joinGL (.scalar _ (.mk0 D d.ne')) 1 from Units.ext <| Matrix.ext fun i j => by
      by_cases e : i = j <;> simp [joinGL, e, a, Prod.ext_iff], absDet_joinGL _ (one_mem _)] at this
    simpa [abs_of_pos d] using this.symm
  refine ⟨Test.dilate a ψ, fun u y => congrArg ψ (funext fun i => Prod.ext rfl (one_mul _)), fun ξ => ?_⟩
  simp only [map_sub, map_smul, Test.mirror_dilate, Fintype.card_fin, i, Test.sub_apply, Test.smul_apply, Test.mirror_mirror, Test.dilate_apply, inv_inv, smul_eq_mul, sub_nonneg]
  gcongr
  by_cases m : a.1 • ξ ∈ box 2 1
  · have m : ξ ∈ box 2 1 := ⟨le_trans (by rw [real_smul, norm_smul]; exact le_mul_of_one_le_left (norm_nonneg _) (l.trans (le_abs_self D))) m.1, by simpa [finite_smul, a] using m.2⟩
    rw [B.3 m, B.3 (by simpa [box] using m)]; simpa using (le_abs_self _).trans ((Test.mirror ψ).norm_le_seminorm 0 _)
  · rw [z _ m]; have := B.1 ξ; have := B.1 (-ξ); have := (Test.mirror ψ).seminorm_nonneg 0; positivity

namespace IsSmoothedChain

theorem exists_lower (h : c.IsSmoothedChain b) : ∃ φ : Test (Fin n) ℝ, ∃ ε > 0, ∃ δ > 0, ∀ A, ∃ a ≥ A, ∀ r ∈ Icc a (a + δ), ε ≤ ∫ x, φ x ∂(b.flow r).measure := by
  obtain ⟨ψ, φ, p, o, wide⟩ := exists_wide (n := n)
  let I (x : Euc (Fin n) × ℝ) := ∫ v, ψ (vec (x.1 + x.2 • v) 0) ∂BallForms.gauss b.q'
  have k : Continuous I := continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun _ => .of_forall fun _ => ψ.norm_le_seminorm 0 _)
    (integrable_const _) (.of_forall fun _ => by fun_prop)
  obtain ⟨a, pos⟩ := (((k.tendsto' (0, 0) (ψ 0) (by simp [I])).comp (tendsto_const_nhds.prodMk_nhds tendsto_exp_atBot)).eventually (eventually_gt_nhds o)).exists
  obtain ⟨ε, e, l⟩ := exists_between pos
  have := b.pos.continuous_of_finiteDimensional
  have k : Continuous fun x : ℝ × (Fin n → ℝ) => exp (-π * (exp (-2 * x.1) * b.quad x.2)) * I (b.pos x.2, exp x.1) := .mul (by unfold BallForms.quad; fun_prop) (k.comp (by fun_prop))
  obtain ⟨δ, d, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((k.tendsto' (a, 0) (I (0, exp a)) (by simp [BallForms.quad])).eventually (eventually_ge_nhds l))
  obtain ⟨K, big⟩ := exists_nat_gt (ψ.level / δ)
  have k0 : (0 : ℝ) < K := big.trans_le' (by positivity)
  refine ⟨φ, ε / K ^ n, by positivity, δ, d, fun A => ?_⟩
  obtain ⟨m, m0, far⟩ := ((eventually_gt_atTop 0).and ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop k0)).eventually_ge_atTop (A - a))).exists
  refine ⟨log (K * m) + a, sub_le_iff_le_add.1 far, fun r R => ?_⟩
  have D : 0 < K * m := mul_pos (mod_cast k0) m0
  have z : (K * m : ℚ) ≠ 0 := mod_cast D.ne'
  obtain ⟨θ, E, nn⟩ := wide (K * m) (mod_cast D)
  have up := c.mass_nonneg_of_mirror 1 (r * c.z) nn
  rw [map_sub, map_smul, mass_apply, mass_apply, h.measure_eq, mul_div_cancel_right₀ _ h.1.ne', sub_nonneg] at up
  have S := SmoothedBallAction.hasSum_term b (shrink (K * m) θ) (r - log (K * m : ℚ))
  simp only [shrink_apply z] at S
  rw [← integral_map (continuous_const_smul _).aemeasurable θ.continuous.aestronglyMeasurable, BlurredBall.map_smul_measure _ z, SmoothedBallAction.flow_flow, add_sub_cancel] at S
  have E (u y) : shrink (K * m) θ (vec u y) = ψ (vec u ((K * m : ℚ) • y)) := by
    rw [shrink_apply z, ← vec_smul, E, ← Rat.cast_smul_eq_qsmul ℝ]; push_cast; rw [inv_smul_smul₀ (by positivity)]
  have low := hasSum_le_inj (fun (v : Fin n → Fin m) => (K * m : ℚ)⁻¹ • fun i => (ψ.level : ℚ) * (v i : ℤ))
    (fun v w e => by simpa [funext_iff, ψ.level_ne_zero, Fin.ext_iff] using smul_right_injective _ (inv_ne_zero z) e)
    (fun _ _ => integral_nonneg fun _ => mul_nonneg (exp_pos _).le ((p _).trans (E _ _).ge)) (fun v => ?_) (hasSum_fintype fun _ => ε) S
  · refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) (low.trans up)) (by positivity)
    simp [mul_pow]; field_simp
  have F (u) : ψ (vec u (b.fin fun i => (ψ.level : ℚ) * (v i : ℤ))) = ψ (vec u 0) := ψ.hasLevel.periodic rfl (by rw [finite_vec, finite_vec, sub_zero]; exact b.fin_mem_lattice.2 ⟨_, rfl⟩)
  simp only [SmoothedBallAction.term, E, map_smul, smul_inv_smul₀ z, F, integral_const_mul]
  refine near (x := (_, _)) (max_le ?_ ((dist_pi_le_iff d.le).2 fun i => ?_))
  · push_cast; exact abs_le.2 ⟨by linarith [R.1], by linarith [R.2]⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, dist_zero_right]; push_cast
  rw [norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_right_comm]
  gcongr; exacts [((div_lt_iff₀ d).1 big).le, (v i).2.le]

theorem atomic (h : c.IsSmoothedChain b) : ∀ s, c.Atomic s := by
  obtain k | ⟨e, k, -⟩ := c.atomic_cases
  · exact k.1
  obtain ⟨φ, ε, p, δ, d, low⟩ := h.exists_lower
  obtain ⟨z, ρ, h⟩ := h
  have l : Tendsto ρ atTop (𝓝 e) := tendsto_atTop_isLUB h.mono.monotone (by convert isLUB_Iio (a := e); ext; rw [← h.atomic_iff, k]; rfl)
  replace l := ((c.continuous_upto φ).tendsto e).comp (l.comp (tendsto_id.atTop_mul_const z))
  obtain ⟨A, small⟩ := eventually_atTop.1 (((l.comp (tendsto_atTop_add_const_right _ δ tendsto_id)).sub l).eventually
    (eventually_lt_nhds (b := c.z * (δ * ε)) (by rw [sub_self]; positivity)))
  obtain ⟨a, g, low⟩ := low A
  refine ((small a g).not_ge ((h.upto_sub ..).trans_ge ?_)).elim
  rw [intervalIntegral.integral_comp_div (fun r => ∫ x, φ x ∂(b.flow r).measure) z.ne']
  simpa [z.ne', z] using intervalIntegral.integral_mono_on (μ := volume) (by linarith) intervalIntegrable_const ((SmoothedBallAction.continuous_flow b φ).intervalIntegrable _ _) low

theorem tailPart_eq_zero (h : c.IsSmoothedChain b) : c.late = 0 := ite_eq_right (by simpa using h.atomic)

theorem det_ne_zero (h : c.IsSmoothedChain b) : b.block.det ≠ 0 := fun z => by
  obtain ⟨x, o, e⟩ := exists_mulVec_eq_zero_iff.2 z
  obtain ⟨t, ξ, rfl⟩ : ∃ t ξ, x = Sum.elim t ξ := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  obtain ⟨q, q'⟩ := (add_eq_zero_iff_of_nonneg (b.zero_le_quad t) (b.q'_nonneg.dotProduct_mulVec_nonneg ξ)).1
    ((SmoothedBallAction.form_block b.toBallForms (Sum.elim t ξ)).symm.trans (by rw [e, dotProduct_zero]))
  obtain ⟨g', g⟩ : b.gᵀ *ᵥ ξ = 0 ∧ b.g *ᵥ t = 0 := by
    simpa [BallForms.block, fromBlocks_mulVec, b.q_nonneg.dotProduct_mulVec_zero_iff.1 q, b.q'_nonneg.dotProduct_mulVec_zero_iff.1 q', neg_mulVec, funext_iff] using e
  suffices ξ = 0 by simp [this, b.eq_zero_of_quad q g] at o
  obtain ⟨ρ, k⟩ := h.2
  refine congrArg (fun x => (real x).ofLp) (c.mirror.eq_zero_of_mem_stab (u := vec (WithLp.toLp 2 ξ) 0) fun _ s s' _ => (c.mirror.isTransform s s').map_add_iff.2 ?_)
  obtain ⟨a, A⟩ := k.atomic_iff.1 (h.atomic (-s'))
  obtain ⟨a', A'⟩ := k.atomic_iff.1 (h.atomic (-s))
  rw [mirror_mirror, ← A, ← A']
  obtain l | l := le_total a' a
  · simp [c.fwd.eq_zero (k.mono.monotone l)]
  have m : MeasurableSet {x | ¬psi (x ⬝ᵥ vec (WithLp.toLp 2 ξ) 0) = 1} :=
    (isOpen_ne_fun (continuous_psi.comp (continuous_id.dotProduct continuous_const)) continuous_const).measurableSet
  rw [ae_iff, k.green_apply l m]
  refine (lintegral_congr fun r => (SmoothedBallAction.measure_apply _ m).trans (ENNReal.tsum_eq_zero.2 fun t => mul_eq_zero_of_right _ ?_)).trans lintegral_zero
  let P : Matrix (Fin 1) (Fin n) ℝ := .of fun _ => ξ
  have := BallForms.map_gauss (b.flow (r / c.z)).q'_nonneg P
  rw [show P * (b.flow (r / c.z)).q' * Pᵀ = 0 by
    rw [Matrix.mul_assoc]; ext
    exact show ξ ⬝ᵥ (exp _ • b.q') *ᵥ ξ = 0 by rw [smul_mulVec, dotProduct_smul]; exact smul_eq_zero_of_right _ q', BallForms.gauss_zero] at this
  refine ae_iff.1 ((ae_of_ae_map (p := (· = 0)) (toEuclideanLin P).continuous_of_finiteDimensional.aemeasurable (by rw [this]; simp)).mono fun v z => ?_)
  have z : ξ ⬝ᵥ v = 0 := congrArg (· 0) z
  have y : ξ ⬝ᵥ (b.flow (r / c.z)).pos (fun i => t i) = 0 := (dotProduct_mulVec ξ b.g _).trans (by rw [← mulVec_transpose, g', zero_dotProduct])
  simp [𝔸.dotProduct_eq, EuclideanSpace.inner_eq_star_dotProduct, z, y, Prod.mk_zero_zero]

theorem det_pos (h : c.IsSmoothedChain b) : 0 < b.block.det := (SmoothedBallAction.exists_dual h.det_ne_zero).1

end IsSmoothedChain

variable (c) in
def flip (M : ℕ) (t : ℝ) : ℝ := c.mirror.time M (-c.radius M t)

namespace IsSmoothedChain

theorem exists_flip (h : c.IsSmoothedChain b) : c.mirror.z = c.z / √b.block.det ∧ ∃ a, ∃ b' : BlurredBall n n, SmoothedBallAction.IsDual b.toBallForms b'.toBallForms ∧ b'.gfᵀ * b.gf = 1 ∧
    c.mirror.IsSmoothedChain (b'.flow (a / c.mirror.z)) ∧ ∀ (M : ℕ) [NeZero M] (t), c.flip M t = -t / √b.block.det - a := by
  obtain ⟨p, b', d, e⟩ := SmoothedBallAction.exists_dual h.det_ne_zero
  have F (a) := SmoothedBallAction.integral_mirror (d.flow a) e
  simp only [SmoothedBallAction.det_flow] at F
  replace p := sqrt_pos.2 p
  generalize √b.block.det = κ at p F
  obtain ⟨ρ, k⟩ := h.2
  have all : (range fun t => -ρ (-κ * t)) = univ := eq_univ_of_forall fun s => have ⟨t, e⟩ := k.atomic_iff.1 (h.atomic (-s)); ⟨t / -κ, by
    simp only [mul_div_cancel₀ t (neg_ne_zero.2 p.ne'), e, neg_neg]⟩
  have B : c.mirror.Blurs b' (c.z / κ) fun t => -ρ (-κ * t) := by
    refine ⟨div_pos h.1 p, fun z => ?_, fun _ _ l => neg_lt_neg (k.mono (by nlinarith)), all ▸ isLowerSet_univ, fun t t' φ => ?_, fun s m => (m (all.ge trivial)).elim⟩
    · obtain ⟨q, g⟩ : b'.g * b.q = 0 ∧ b'.g * b.gᵀ = 1 := by
        have := d
        simp only [SmoothedBallAction.IsDual, BallForms.block, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj, z, transpose_zero, Matrix.zero_mul, add_zero] at this
        exact this.2.2
      have q : b.q = 0 := by rw [← b.q.one_mul, ← mul_eq_one_comm.1 g, Matrix.mul_assoc, q, Matrix.mul_zero]
      have : NeZero n := ⟨c.dim_ne_zero⟩
      simpa [BallForms.quad, q] using h.quad_pos one_ne_zero
    have E (s) := c.mirror.upto_add_mirror (-s) φ
    simp only [neg_neg, mirror_mirror] at E
    rw [eq_sub_of_add_eq (E _), eq_sub_of_add_eq (E _), sub_sub_sub_cancel_left, k.upto_sub, intervalIntegral.integral_symm, ← intervalIntegral.smul_integral_comp_mul_left,
      neg_smul, neg_neg, ← intervalIntegral.integral_smul]
    congr with r; rw [smul_eq_mul, F]; congr 3; field_simp
  obtain ⟨a, C⟩ := B.exists_centred
  refine ⟨C.z_eq, a, b', d, e, C.z_eq ▸ C.isBlurred, fun M _ t => .trans ?_ (C.time_eq M _)⟩
  conv_lhs => rw [← k.time_eq M t, flip, (h.atomic _).radius_time M]
  congr 3; field_simp; ring

theorem mirror_z (h : c.IsSmoothedChain b) : c.mirror.z = c.z / √b.block.det := h.exists_flip.1

theorem exists_mirror (h : c.IsSmoothedChain b) : ∃ b' : BlurredBall n n, c.mirror.IsSmoothedChain b' ∧ b'.gfᵀ * b.gf = 1 ∧
    ∀ t, (b'.flow (c.flip 1 t / c.mirror.z)).blockᵀ * (b.flow (t / c.z)).block = 1 := by
  obtain ⟨z, a, b', d, e, k, f⟩ := h.exists_flip
  refine ⟨_, k, e, fun t => .trans ?_ (d.flow (t / c.z))⟩
  have := sqrt_pos.2 h.det_pos
  rw [SmoothedBallAction.flow_flow, f, z]; congr 5; field_simp; ring

end IsSmoothedChain

theorem IsSmoothedChain.flip_eq (M : ℕ) [NeZero M] {b : BlurredBall n n} (h : c.IsSmoothedChain b) (t) : c.flip M t = c.flip 1 0 - c.mirror.z / c.z * t := by
  obtain ⟨z, a, -, -, -, -, f⟩ := h.exists_flip
  have := h.1
  rw [f, f, z]; field_simp; ring

end Grand.Chain
