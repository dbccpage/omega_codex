import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.UnitExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.ProcyclicSubgroups.LogarithmOfPowers

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : Fr p}

theorem exists_conj_eq_kappa_pow_apply {x q q' : X.Q} {e : X.E} (hx : x ≠ 1) (a : X.κ e x ∈ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure)
    (b : X.κ e⁻¹ x ∈ (Subgroup.zpowers (q' * x * q'⁻¹)).topologicalClosure) (k : ℕ) :
    ∃ s, ∃ y ∈ nfC x k, X.κ ((e ^ (p - 1)) ^ p ^ k) x = s * (x * y) * s⁻¹ := by
  have z := nf_conj q⁻¹ a
  rw [inv_inv, show q⁻¹ * (q * x * q⁻¹) * q = x by group] at z
  obtain ⟨j, d⟩ := nf_dec x (k + 1) z
  have n := nf_unit hx d b
  obtain ⟨t, w⟩ := prime_pow_dvd_pow_totient_sub_one n k
  obtain ⟨s, y, m, h⟩ := exists_action_pow_eq_conj_pow_mul z d (p ^ k * (p - 1))
  have o : 1 ≤ j ^ (p ^ k * (p - 1)) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun e => n (e ▸ dvd_zero p))
  refine ⟨s, _, powerFiltration_antitone₂ x k.le_succ (mul_mem (pow_mem (pow_pow_mem_powerFiltration x (k + 1)) t) m), ?_⟩
  rw [← pow_mul, mul_comm (p - 1), h, ← pow_mul, ← w, ← mul_assoc x, ← pow_succ', Nat.sub_add_cancel o]

theorem lg_eq_zero_of_quadratic_bound (an : LogarithmConvergenceBounds) {x : X.Q} (hx : x ≠ 1) {U : OpenSubgroup X.E}
    (H : ∀ e ∈ U, ∃ q, X.κ e x ∈ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure) {f : X.F} (h : f ∈ evS X)
    (cl : ∀ y z, f (y * z) = f (z * y)) {C : ℝ} (b : ∀ k, ∀ y ∈ nfC x k, ‖f (x * y) - f x‖ ≤ (‖(p : ℂ_[p])‖ ^ k) ^ 2 * C) (u : X.E) :
    ActionLogarithm u f x = 0 := by
  have pp : p.Prime := Fact.out
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  have fi : Finite (X.E ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  obtain ⟨m, m0, -, mu⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite u
  obtain ⟨q, a⟩ := H _ mu
  obtain ⟨q', a'⟩ := H _ (U.toSubgroup.inv_mem mu)
  have t := tendsto_difference_quotient_pow_mul_lg an u h x (m * (p - 1))
  have z := tendsto_nhds_unique t (squeeze_zero_norm (a := fun k => ‖(p : ℂ_[p])‖ ^ k * C) (fun k => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1).mul_const C))
  · exact (mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 (mul_ne_zero m0.ne' (Nat.sub_ne_zero_of_lt pp.one_lt)))
  · obtain ⟨s, y, w, e⟩ := exists_conj_eq_kappa_pow_apply hx a a' k
    have o : 0 < ‖(p : ℂ_[p])‖ ^ k := pow_pos (norm_pos_iff.2 p0) k
    rw [pow_mul u, e, cl, inv_mul_cancel_left, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ o, ← mul_assoc, ← sq]
    exact b k y w

theorem nf_of_an_of_go : LogarithmConvergenceBounds → UnboundedOrbitRank → NoFixedCyclicClass := by
  intro an go p _ X x hx U
  by_contra! H
  obtain ⟨c, u, f, h, d⟩ := go p X x hx 2
  choose a R e using fun i => exists_apply_mul_pow_sub_eq_linear_add (h i).1 x
  obtain ⟨v, v0, w⟩ : ∃ v : Fin 2 → ℂ_[p], v ≠ 0 ∧ v 0 * a 0 + v 1 * a 1 = 0 := by
    by_cases z : a 0 = 0
    · exact ⟨![1, 0], fun t => by simpa using congrFun t 0, by simp [z]⟩
    · exact ⟨![-a 1, a 0], fun t => z (congrFun t 1), by simp [mul_comm]⟩
  have m i : f i ∈ evS X := mem_evS_of_polynomialOnSubgroup an isOpen_univ (h i).1
  have m' i := (evS X).smul_mem (v i) (m i)
  obtain ⟨C, b⟩ := exists_quadratic_bound_on_nfC (f := v 0 • f 0 + v 1 • f 1) (((h 0).1.1.const_smul _).add ((h 1).1.1.const_smul _)) (x := x)
    (R := v 0 • R 0 + v 1 • R 1) fun n => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_smul]
      linear_combination v 0 * e 0 n + v 1 * e 1 n + n * w
  refine d (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v0, funext fun i => ?_⟩)
  have z := lg_eq_zero_of_quadratic_bound an hx H (add_mem (m' 0) (m' 1)) (fun y z => by simp only [Pi.add_apply, Pi.smul_apply, (h 0).2 y z, (h 1).2 y z]) b (u i).1
  rw [(evOp_logarithm an _).add _ (m' 0) _ (m' 1), (evOp_logarithm an _).smul _ _ (m 0), (evOp_logarithm an _).smul _ _ (m 1)] at z
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using z

end ProPGrothendieck.SurfaceGroupOuterActions
