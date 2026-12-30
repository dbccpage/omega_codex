import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.CartanClosedSubgroup.PadicLogarithm

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Cartan
open Filter Topology

variable (p : ℕ) [Fact p.Prime] {G A B : Type} [Group G] [NormedRing A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A]
  [ProperSpace A] [NormedRing B] [NormedAlgebra ℚ_[p] B] [IsUltrametricDist B] [CompleteSpace B]

include p in
theorem exists_closer_approximation_norm_le (ρ : G →* A) (π : G →* B) : ∃ C > 0, ∀ g, ‖ρ g - 1‖ ≤ 4⁻¹ → ‖π g - 1‖ ≤ 4⁻¹ → ρ g ≠ 1 →
    ∃ h, ‖ρ h - ρ g‖ < ‖ρ g - 1‖ ∧ ‖π h - 1‖ ≤ 4⁻¹ ∧ ‖π h - 1‖ ≤ C * ‖ρ g - 1‖ := by
  let U := {g // ‖ρ g - 1‖ ≤ 4⁻¹ ∧ ‖π g - 1‖ ≤ 4⁻¹ ∧ ρ g ≠ 1}
  obtain ⟨t, ht, pos, lt⟩ : ∃ t, ‖(p : ℚ_[p])‖ = t ∧ 0 < t ∧ t < 1 :=
    ⟨_, rfl, norm_pos_iff.2 (NeZero.ne _), Padic.norm_p_lt_one⟩
  choose j lower upper using fun g : U =>
    exists_nat_pow_near_of_lt_one (norm_sub_pos_iff.2 g.2.2.2) (g.2.1.trans (by norm_num)) pos lt
  obtain ⟨v, hv⟩ : ∃ v : U → A, ∀ g : U, log p (ρ g) = (p : ℚ_[p]) ^ j g • v g :=
    ⟨_, fun g => (smul_inv_smul₀ (padic_cast_prime_pow_ne_zero _) _).symm⟩
  have bounded : v '' .univ ⊆ Metric.closedBall 0 1 := Set.image_subset_iff.2 fun g _ => by
    have := upper g
    rw [← norm_log p g.2.1, hv, norm_smul, norm_pow, ht] at this
    exact mem_closedBall_zero_iff.2 ((mul_le_iff_le_one_right (by positivity)).1 this)
  obtain ⟨s, -, finite, cover⟩ := Set.exists_subset_image_finite_and.1
    (Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 1).totallyBounded.subset bounded) t pos)
  obtain ⟨J, hJ⟩ := (finite.image j).bddAbove
  refine ⟨(t ^ (J + 1))⁻¹, by positivity, ?_⟩
  suffices ∀ g : U, ∃ (k : U) (e : ℕ), j g = e + j k ∧ j k ≤ J ∧ ‖v k - v g‖ < t by
    intro g' h₁ h₂ h₃
    obtain ⟨g, rfl⟩ : ∃ g : U, g.1 = g' := ⟨⟨g', h₁, h₂, h₃⟩, rfl⟩
    obtain ⟨k, e, he, le, near⟩ := this g
    refine ⟨k.1 ^ p ^ e, lt_trans ?_ (lower g), map_pow π _ _ ▸ norm_pow_sub_one_le k.2.2.1 _, ?_⟩
    · rw [map_pow, ← norm_log_sub_log p (norm_pow_sub_one_le k.2.1 _) h₁, log_pow p k.2.1, hv, hv, smul_smul,
        Nat.cast_pow, ← pow_add, ← he, ← smul_sub, norm_smul, norm_pow, ht, pow_succ]
      gcongr
    rw [map_pow, ← norm_log p (norm_pow_sub_one_le k.2.2.1 _), log_pow p k.2.2.1, norm_smul, norm_log p k.2.2.1,
      Nat.cast_pow, norm_pow, ht, le_inv_mul_iff₀ (by positivity), ← mul_assoc, ← pow_add]
    exact (mul_le_of_le_one_right (by positivity) (k.2.2.1.trans (by norm_num))).trans
      ((pow_le_pow_of_le_one pos.le lt.le (by omega)).trans (lower g).le)
  intro g
  by_cases le : j g ≤ J
  · exact ⟨g, 0, by simp, le, by simpa⟩
  obtain ⟨_, ⟨k, hk, rfl⟩, near⟩ := Set.mem_iUnion₂.1 (cover ⟨g, trivial, rfl⟩)
  have := hJ ⟨k, hk, rfl⟩
  exact ⟨k, j g - j k, by omega, this, mem_ball_iff_norm'.1 near⟩

variable [TopologicalSpace G] [CompactSpace G] {ρ : G →* A} {π : G →* B} (hρ : Continuous ρ) (hπ : Continuous π)
include hρ hπ

include p in
theorem exists_mem_ker : ∃ C, ∀ g, ‖ρ g - 1‖ ≤ 4⁻¹ → ‖π g - 1‖ ≤ 4⁻¹ → ∃ n, ρ n = 1 ∧ ‖π n - π g‖ ≤ C * ‖ρ g - 1‖ := by
  obtain ⟨C, pos, step⟩ := exists_closer_approximation_norm_le p ρ π
  refine ⟨C, fun g h₁ h₂ => ?_⟩
  let S := {n | ‖π n - π g‖ ≤ min 4⁻¹ (C * ‖ρ g - 1‖)}
  have hg : g ∈ S := by
    simp only [S, Set.mem_setOf, sub_self, norm_zero]
    positivity
  obtain ⟨n, hn, least⟩ := (show IsClosed S from isClosed_le (by fun_prop) continuous_const).isCompact.exists_isMinOn
    ⟨g, hg⟩ (f := fun n => ‖ρ n - 1‖) (by fun_prop)
  rw [isMinOn_iff] at least
  refine ⟨n, by_contra fun ne => ?_, (le_min_iff.1 hn).2⟩
  have n₁ := (least g hg).trans h₁
  have n₂ := norm_sub_le_trans (le_min_iff.1 hn).1 h₂
  obtain ⟨h, closer, near, small⟩ := step n n₁ n₂ ne
  refine closer.not_ge ((least (h⁻¹ * n) (norm_sub_le_trans ?_ hn)).trans_eq ?_)
  · rw [← norm_mul_left near, mul_sub, ← map_mul, mul_inv_cancel_left, norm_sub_rev, ← sub_one_mul, norm_mul_right n₂]
    exact le_min near (by grw [small, least g hg])
  · rw [← norm_mul_left (norm_sub_le_trans (closer.le.trans n₁) n₁), mul_sub_one, ← map_mul, mul_inv_cancel_left,
      norm_sub_rev]

variable {p} {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] (φ : B →L[ℚ_[p]] V)
  (hφ : ∀ n, ρ n = 1 → φ (π n - 1) = 0)
include hφ

theorem exists_norm_le : ∃ C, ∀ (g : ℕ → G) x y, HasTangent p (ρ <| g ·) x → HasTangent p (π <| g ·) y →
    ‖φ y‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := exists_mem_ker p hρ hπ
  refine ⟨‖φ‖ * C, fun g x y hx hy =>
    le_of_tendsto_of_tendsto ((φ.continuous.tendsto y).comp hy).norm ((Tendsto.norm hx).const_mul _) ?_⟩
  have pos : (0 : ℝ) < 4⁻¹ := by norm_num
  filter_upwards [hx.tendsto_one.eventually (eventually_norm_sub_lt 1 pos),
    hy.tendsto_one.eventually (eventually_norm_sub_lt 1 pos)] with j h₁ h₂
  obtain ⟨n, hn, le⟩ := hC _ h₁.le h₂.le
  rw [Function.comp_apply, map_smul, norm_smul, norm_smul, mul_left_comm, ← sub_add_sub_cancel _ (π n), map_add,
    hφ n hn, add_zero]
  grw [φ.le_opNorm, norm_sub_rev (π _), le, mul_assoc]

theorem map_sum_eq_zero {ι : Type} [Fintype ι] {g : ι → ℕ → G} {x : ι → A} {y : ι → B}
    (hx : ∀ i, HasTangent p (ρ <| g i ·) (x i)) (hy : ∀ i, HasTangent p (π <| g i ·) (y i)) {c : ι → ℚ_[p]}
    (hc : ∑ i, c i • x i = 0) : φ (∑ i, c i • y i) = 0 := by
  obtain ⟨C, hC⟩ := exists_norm_le hρ hπ φ hφ
  let T : AddSubmonoid (A × B) :=
    { carrier := {z | ∃ g : ℕ → G, HasTangent p (ρ <| g ·) z.1 ∧ HasTangent p (π <| g ·) z.2}
      zero_mem' := ⟨1, by simp [hasTangent_one]⟩
      add_mem' := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g * g', by simpa using h.1.mul h'.1, by simpa using h.2.mul h'.2⟩ }
  have integral (d : ι → ℤ_[p]) : ‖φ (∑ i, (d i : ℚ_[p]) • y i)‖ ≤ C * ‖∑ i, (d i : ℚ_[p]) • x i‖ := by
    have (i : ι) : Continuous fun d : ι → ℤ_[p] => (d i : ℚ_[p]) := continuous_subtype_val.comp (continuous_apply i)
    refine (DenseRange.piMap fun _ => PadicInt.denseRange_natCast).induction_on d
      (isClosed_le (by fun_prop) (by fun_prop)) fun d => ?_
    obtain ⟨g, h⟩ : ∑ i, d i • (x i, y i) ∈ T := sum_mem fun i _ => T.nsmul_mem ⟨g i, hx i, hy i⟩ _
    simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Pi.map_apply, PadicInt.coe_natCast,
      Nat.cast_smul_eq_nsmul] using hC g _ _ h.1 h.2
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i =>
    (tendsto_prime_pow.mul_const (c i)).norm.eventually_le_const (u := 1) (by simp)).exists
  simpa only [mul_smul, ← Finset.smul_sum, hc, smul_zero, norm_zero, mul_zero, norm_le_zero_iff, map_smul,
    smul_eq_zero_iff_right (padic_cast_prime_pow_ne_zero j)] using integral fun i => ⟨_, hj i⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Cartan
