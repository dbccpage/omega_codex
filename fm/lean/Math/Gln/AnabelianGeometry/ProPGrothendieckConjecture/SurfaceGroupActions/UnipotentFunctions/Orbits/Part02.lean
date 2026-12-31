import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Orbits.DifferenceQuotient

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Filter Matrix IsUltrametricDist
open ProPGrothendieck.SurfaceGroupOuterActions.C (exists_norm_le_mul_norm_vecMul_of_le_det pow_mul_dvd_index_of_norm_sub_le eventually_mul_inv_pow_lt norm_mul_le_of_le_of_mul_le)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem continuous_log_action_matrix (an : LogarithmConvergenceBounds₂) {c j} (u : Fin j → X.G) (f : Fin j → X.F) (h : ∀ i, IsKilledByIteratedDifferences ⊤ c (f i)) : Continuous fun q => of fun a i => ActionLogarithm₂ (u a).1 (f i) q :=
  continuous_matrix fun a i => (difference_quotient_uniform_and_norm_le an (by simp) (h i) _).1
theorem pow_dvd_mul_index_of_det_bound (an : LogarithmConvergenceBounds₂) {c j} (u : Fin j → X.G) (f : Fin j → X.F) (h : ∀ i, IsKilledByIteratedDifferences ⊤ c (f i)) (cl : ∀ i y z, f i (y * z) = f i (z * y)) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ c' in atTop, ∀ m, ∀ N : OpenNormalSubgroup X.Q, N = PolynomialFunctionStabiliser X c m → ∀ q, ε ≤ ‖(of fun a i => ActionLogarithm₂ (u a).1 (f i) q).det‖ →
      ∀ S : Subgroup X.G, (∀ u, u ∈ S ↔ ∃ y, (y * q * y⁻¹)⁻¹ * X.κ u q ∈ N) → p ^ (j * m) ∣ p ^ c' * S.index := by
  obtain ⟨K, K0, hK⟩ := exists_norm_le_mul_norm_vecMul_of_le_det _ (continuous_log_action_matrix an u f h) e0
  obtain ⟨k, v, hv⟩ := norm_difference_sub_vecMul_log_action_le an u f h (η := (2 * K)⁻¹) (by positivity)
  choose M hM using fun i => norm_translate_sub_le_of_degreeBelow₂ an (h i)
  obtain ⟨e, he⟩ := (eventually_mul_inv_pow_lt (p := p) (2 * K * (‖((p : ℂ_[p]) ^ k)⁻¹‖ * ‖M‖)) one_pos).exists
  filter_upwards [eventually_ge_atTop (j * e)] with c' hc m N hN q hq S hS
  have mem : ∀ x, x ∈ N ↔ x ∈ PolynomialFunctionStabiliser X c m := fun x => by rw [← hN]; rfl
  rcases le_total m e with a | a
  · exact (pow_dvd_pow _ ((Nat.mul_le_mul_left j a).trans hc)).mul_right _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le a
  rw [mul_add, pow_add]
  refine mul_dvd_mul (pow_dvd_pow _ hc) (pow_mul_dvd_index_of_norm_sub_le S (fun w => ?_) j n v fun t t' s => ?_)
  · obtain ⟨r, hr⟩ := exists_pow_action_trivial_mod an N w.1
    refine ⟨r, fun b => (hS _).2 ⟨1, ?_⟩⟩
    simpa using (mem _).2 (action_mem_level_subgroup ((mem _).1 (hr (X.κ b.1⁻¹ q))) b.1)
  obtain ⟨y, hy⟩ := (hS _).1 s
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  have b : ∀ i, ‖f i (X.κ (v t) q) - f i (X.κ (v t') q)‖ ≤ ‖M‖ * (p : ℝ)⁻¹ ^ (e + n) := fun i => by
    have := hM i _ _ (action_mem_level_subgroup ((mem _).1 hy) (v t).1) (X.κ (v t) (y * q * y⁻¹))
    rw [← map_mul, mul_inv_cancel_left, map_mul (X.κ (v t)), cl, ← map_mul (X.κ (v t)), ← mul_assoc, inv_mul_cancel, one_mul, norm_sub_rev] at this
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · simp
    · gcongr; exact (le_abs_self _).trans (norm_le_pi_norm M i)
  have d := (hK q hq fun a => (t a : ℂ_[p]) - t' a).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_le_norm_add_norm_sub _ _).trans (add_le_add (norm_mul_le_of_le_of_mul_le le_rfl (b i) le_rfl) (hv t t' q i))) K0.le)
  rw [mul_add, mul_left_comm K _ (2 * K)⁻¹, show K * (2 * K)⁻¹ = 2⁻¹ by field_simp, pow_add] at d
  rw [← inv_pow]
  have := mul_le_mul_of_nonneg_right he.le (pow_pos p0 n).le
  linarith
theorem unipotentOrbits_O2_of_AN : LogarithmConvergenceBounds₂ → O2 := fun an p _ X S go O j => by
  choose c u f h d using fun x : {q | AvoidsConjugacyClasses S O.toSubgroup q} => go O x.1 x.2 j
  have k : IsClosed {q | AvoidsConjugacyClasses S O.toSubgroup q} := by
    simp only [AvoidsConjugacyClasses, Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_biInter fun c _ => O.isOpen.isClosed_compl.preimage (by fun_prop : Continuous fun q => c⁻¹ * (y * q * y⁻¹))
  obtain ⟨t, ht⟩ := k.isCompact.elim_finite_subcover
    (fun x : {q | AvoidsConjugacyClasses S O.toSubgroup q} => {q | ‖(of fun a i => ActionLogarithm₂ (u x a).1 (f x i) x).det‖ / 2 < ‖(of fun a i => ActionLogarithm₂ (u x a).1 (f x i) q).det‖})
    (fun x => isOpen_lt continuous_const (continuous_log_action_matrix an _ _ fun i => (h x i).1).matrix_det.norm)
    fun x m => Set.mem_iUnion.2 ⟨⟨x, m⟩, half_lt_self (norm_pos_iff.2 (d ⟨x, m⟩))⟩
  filter_upwards [(eventually_all_finset t).2 fun x _ => eventually_ge_atTop (c x)] with c0 h0
  filter_upwards [(eventually_all_finset t).2 fun x m => pow_dvd_mul_index_of_det_bound an (u x) (f x) (fun i => unipotent_mono (h x i).1 le_rfl (h0 x m)) (fun i => (h x i).2)
    (half_pos (norm_pos_iff.2 (d x)))] with c' h1 m _ N hN q hq
  obtain ⟨x, m1, m2⟩ := Set.mem_iUnion₂.1 (ht hq)
  exact h1 x m1 m N hN q (le_of_lt m2)
end ProPGrothendieck.SurfaceGroupOuterActions.K
