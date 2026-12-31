import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in
theorem exists_local_exponential : ∃ (E G : ℂ_[p] → ℂ_[p]) (r : ℝ), 0 < r ∧ Tendsto G (𝓝 0) (𝓝 1) ∧ (∀ y, E y - 1 = y * G y) ∧ ContinuousOn E (Metric.ball 0 r) ∧ ∀ a b, ‖a‖ < r → ‖b‖ < r → E (a + b) = E a * E b := by
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have l := FormalMultilinearSeries.le_radius_of_bound (NormedSpace.expSeries ℂ_[p] ℂ_[p]) 1 (r := (p : NNReal)⁻¹) fun n => by
    rw [NormedSpace.expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, NNReal.coe_inv, inv_pow, NNReal.coe_natCast, mul_inv_le_iff₀ (by positivity), one_mul, norm_inv,
      ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
    exact pow_le_pow_right₀ p1.le (padicValNat_factorial_le p n)
  have d := hasDerivAt_exp_zero_of_radius_pos (𝕂 := ℂ_[p]) (lt_of_lt_of_le (by simp) l)
  have s : Metric.ball (0 : ℂ_[p]) ((p : NNReal)⁻¹ : NNReal) ⊆ Metric.eball 0 (NormedSpace.expSeries ℂ_[p] ℂ_[p]).radius := by
    rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball l
  refine ⟨_, dslope NormedSpace.exp 0, _, by simpa using hp.out.pos, ?_, fun y => by simpa using (sub_smul_dslope NormedSpace.exp 0 y).symm, NormedSpace.continuousOn_exp.mono s,
    fun a b u v => NormedSpace.exp_add_of_mem_ball (s (mem_ball_zero_iff.2 u)) (s (mem_ball_zero_iff.2 v))⟩
  have := continuousAt_dslope_same.2 d.differentiableAt
  rwa [ContinuousAt, dslope_same, d.deriv] at this
variable {V : Type} [Group V] [TopologicalSpace V] (Ψ : ContinuousCharacterPoint p V)
theorem exists_characters_tendsto_tangent_direction [CompactSpace V] {x : V → ℂ_[p]} (c : Continuous x) (a : ∀ u v, x (u * v) = x u + x v) : ∃ (s : ℕ → ℂ_[p]) (P : ℕ → ContinuousCharacterPoint p V), (∀ n, s n ≠ 0) ∧ Tendsto s atTop (𝓝 0) ∧ (∀ y, x y = 0 → ∀ n, (P n).1 y = Ψ.1 y) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ‖(s n)⁻¹ * ((P n).1 y - Ψ.1 y) - Ψ.1 y * x y‖ ≤ ε := by
  obtain ⟨E, G, r, r0, g, e, cE, aE⟩ := exists_local_exponential p
  obtain ⟨B, B0, hB⟩ := (isCompact_range (c.prodMk (Ψ.2.mul c))).isBounded.exists_pos_norm_le
  replace hB : ∀ y, ‖x y‖ ≤ B ∧ ‖Ψ.1 y * x y‖ ≤ B := fun y => norm_prod_le_iff.1 (hB _ ⟨y, rfl⟩)
  obtain ⟨q, q0, q1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one q1
  have sm : ∀ δ > 0, ∀ᶠ n in atTop, ∀ y, ‖q ^ n * x y‖ < δ := fun δ d => ((t.norm.mul_const B).eventually_lt_const (by simpa using d)).mono fun n h y =>
    (norm_mul_le_of_le le_rfl (hB y).1).trans_lt h
  obtain ⟨N, h⟩ := eventually_atTop.1 (sm r r0)
  replace h := fun n => h (n + N) (N.le_add_left n)
  have E0 : E 0 = 1 := by simpa [sub_eq_zero] using e 0
  have x1 : x 1 = 0 := by simpa using a 1 1
  have : ∀ n, ∃ P : ContinuousCharacterPoint p V, ∀ y, P.1 y = Ψ.1 y * E (q ^ (n + N) * x y) := fun n => by
    let χ : V →* ℂ_[p] := ⟨⟨fun y => Ψ.1 y * E (q ^ (n + N) * x y), by simp [x1, E0]⟩, fun u v => by simp only [a, mul_add, aE _ _ (h n u) (h n v), map_mul]; ring⟩
    have k : Continuous fun y => E (q ^ (n + N) * x y) := cE.comp_continuous (f := fun y => q ^ (n + N) * x y) (continuous_const.mul c) fun y => mem_ball_zero_iff.2 (h n y)
    exact ⟨⟨χ, Ψ.2.mul k⟩, fun _ => rfl⟩
  choose P hP using this
  refine ⟨fun n => q ^ (n + N), P, fun n => pow_ne_zero _ (norm_pos_iff.1 q0), (tendsto_add_atTop_iff_nat N).2 t, fun y o n => by simp [hP, o, E0], fun ε e0 => ?_⟩
  obtain ⟨δ, d, k⟩ := Metric.tendsto_nhds_nhds.1 g (ε / B) (by positivity)
  refine ((tendsto_add_atTop_nat N).eventually (sm δ d)).mono fun n o y => ?_
  rw [hP, ← mul_sub_one, e, mul_left_comm, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_pos_iff.1 q0)), ← mul_assoc, ← mul_sub_one, ← mul_div_cancel₀ ε B0.ne']
  refine norm_mul_le_of_le (hB y).2 ?_
  rw [← dist_eq_norm]
  exact (k ((dist_zero_right _).trans_lt (o y))).le
theorem exists_tendsto_difference_quotient_bounded {t : ℕ → ℂ_[p]} {P : ℕ → ContinuousCharacterPoint p V} {z : V → ℂ_[p]} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y, ‖t n * ((P n).1 y - Ψ.1 y) - z y‖ ≤ ε) {φ} (m : φ ∈ BoundedCharacterFunctions p V) :
    ∃ d, Tendsto (fun n => t n * (φ (P n).1 - φ Ψ.1)) atTop (𝓝 d) := by
  induction m using Submodule.span_induction with
  | mem φ m =>
    obtain ⟨a, m⟩ := m
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε e => ?_)
    obtain ⟨N, h⟩ := eventually_atTop.1 (h (ε / 2) (half_pos e))
    refine ⟨N, fun n l => (le_of_tendsto' ((((m _ (P n).2).sub (m _ Ψ.2)).const_mul (t n)).dist (((m _ (P N).2).sub (m _ Ψ.2)).const_mul (t N))) fun k => ?_).trans_lt (half_lt_self e)⟩
    simp only [dist_eq_norm, Finsupp.sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos e).le fun y _ => ?_
    rw [show ∀ a b c d e f : ℂ_[p], a * (c * d - c * f) - b * (c * e - c * f) = c * (a * (d - f) - z y + -(b * (e - f) - z y)) from fun _ _ _ _ _ _ => by ring, ← one_mul (ε / 2)]
    exact norm_mul_le_of_le (IsUltrametricDist.norm_intCast_le_one _ _) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h n l y) ((norm_neg _).trans_le (h N le_rfl y))))
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, a⟩ := a
    obtain ⟨_, b⟩ := b
    exact ⟨_, (a.add b).congr fun n => by simp only [Pi.add_apply]; ring⟩
  | smul c _ _ a =>
    obtain ⟨_, a⟩ := a
    exact ⟨_, (a.const_mul (algebraMap _ _ c)).congr fun n => by simp only [Pi.smul_apply, Algebra.smul_def]; ring⟩
theorem derivativesAtPoint_holds : DerivativesAtPoint := by
  intro p _ V _ _ _ fv Ψ x m
  have := fv.1
  obtain ⟨s, P, s0, s1, k, h⟩ := exists_characters_tendsto_tangent_direction Ψ (mem_Zc_iff_continuous_cocycle.1 m).1 (by simpa using (mem_Zc_iff_continuous_cocycle.1 m).2)
  have : ∀ f : Br p V, ∃ d, Tendsto (fun n => (s n)⁻¹ * (vl (P n) f - vl Ψ f)) atTop (𝓝 d) := fun f => by
    obtain ⟨φ, m, e⟩ := exists_boundedFunction_eq_value f
    simpa only [e] using exists_tendsto_difference_quotient_bounded Ψ h m
  choose D d using this
  have v : ∀ f, Tendsto (fun n => vl (P n) f) atTop (𝓝 (vl Ψ f)) := fun f => by
    simpa only [mul_inv_cancel_left₀ (s0 _), add_sub_cancel, zero_mul, add_zero] using (s1.mul (d f)).const_add (vl Ψ f)
  have D1 : D 1 = 0 := tendsto_nhds_unique (d 1) (by simp)
  have Da : ∀ f g, D (f + g) = D f + D g := fun f g => tendsto_nhds_unique (d _) (((d f).add (d g)).congr fun n => by simp only [map_add]; ring)
  have Dm : ∀ f g, D (f * g) = vl Ψ f * D g + D f * vl Ψ g := fun f g => tendsto_nhds_unique (d _) ((((d g).const_mul _).add ((d f).mul (v g))).congr fun n => by simp only [map_mul]; ring)
  refine ⟨RingHom.mk' ⟨⟨fun f => (⟨vl Ψ f, D f⟩ : DualNumber ℂ_[p]), TrivSqZeroExt.ext (map_one (vl Ψ)) D1⟩, fun f g => TrivSqZeroExt.ext (map_mul (vl Ψ) f g) (Dm f g)⟩
    fun f g => TrivSqZeroExt.ext (map_add (vl Ψ) f g) (Da f g), P, _, fun f => ⟨rfl, d f⟩, fun y => ⟨tendsto_nhds_unique (d _) (Metric.tendsto_nhds.2 fun ε e => ?_), k y⟩⟩
  exact (h _ (half_pos e)).mono fun n o => (dist_eq_norm _ _).trans_lt ((o y).trans_lt (half_lt_self e))
end ProPGrothendieck.VirtuallySolubleAction
