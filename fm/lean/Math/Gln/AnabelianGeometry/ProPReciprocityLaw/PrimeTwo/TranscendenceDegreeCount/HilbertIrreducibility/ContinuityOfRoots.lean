import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
open Filter Topology Polynomial

theorem exists_rpow_of_eventually {n : ℕ} (hn : n ≠ 0) {q : ℝ → Prop} (h : ∀ᶠ η in 𝓝 0, q η) :
    ∃ ε > (0 : ℝ), q (((n + 1) * ε) ^ (n : ℝ)⁻¹) :=
  ((Continuous.tendsto' (f := fun ε : ℝ => ((n + 1) * ε) ^ (n : ℝ)⁻¹)
    (Continuous.rpow_const (by fun_prop) fun _ => .inr (by positivity)) 0 0 (by simp [hn])).eventually h).exists_gt

variable {α K : Type} [NormedField K] {U : Ultrafilter α} {z : α → K}

theorem eventually_le_norm_sub {b : K} (h : ¬ Tendsto z U (𝓝 b)) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ᶠ k in U, η * max ‖z k‖ 1 ≤ ‖z k - b‖ := by
  simp only [Metric.tendsto_nhds, not_forall, ← Ultrafilter.eventually_not, not_lt, dist_eq_norm] at h
  obtain ⟨δ, hδ, h⟩ := h
  filter_upwards [eventually_le_nhds (show 0 < δ / (δ + ‖b‖ + 1) by positivity)] with η hη
  filter_upwards [h] with k hk
  have := norm_nonneg b
  have le : max ‖z k‖ 1 ≤ ‖z k - b‖ + ‖b‖ + 1 :=
    max_le (by linarith [norm_sub_norm_le (z k) b]) (by linarith)
  refine (mul_le_mul hη le (by positivity) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem exists_tendsto_of_monic [IsAlgClosed K] {R : Type} [CommRing R] {f : α → R →+* K} {g : R →+* K}
    (h : ∀ r, Tendsto (f · r) U (𝓝 (g r))) {P : R[X]} (hP : P.Monic) (hz : ∀ k, P.eval₂ (f k) (z k) = 0) :
    ∃ b, Tendsto z U (𝓝 b) := by
  classical
  by_contra! no
  have hn : P.natDegree ≠ 0 := fun e => by
    obtain ⟨k⟩ := nonempty_of_neBot (U : Filter α)
    simpa [hP.natDegree_eq_zero.1 e] using hz k
  obtain ⟨ε, hε, far⟩ := exists_rpow_of_eventually hn <|
    (eventually_all_finset (P.map g).roots.toFinset).2 fun b _ => eventually_le_norm_sub (no b)
  obtain ⟨k, far, near⟩ := (((eventually_all_finset _).2 far).and <|
    (eventually_all_finset P.support).2 fun i _ => Metric.tendsto_nhds.1 (h (P.coeff i)) ε hε).exists
  obtain ⟨b, hb, lt⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε ((eval_map ..).trans (hz k))
    (hP.map (f k)) (hP.map g) (by simp only [hP.natDegree_map]) (fun i => by
      by_cases e : P.coeff i = 0
      · simpa [e]
      · simpa [dist_eq_norm'] using near i (mem_support_iff.2 e)) (IsAlgClosed.splits _)
  rw [hP.natDegree_map] at lt
  exact lt.not_ge (far b (Multiset.mem_toFinset.2 hb))

theorem dense_isAlgebraic (p : ℕ) [Fact p.Prime] : Dense {c : ℂ_[p] | IsAlgebraic ℚ c} := by
  refine dense_closure.1 (Dense.mono (Set.range_subset_iff.2 fun a => ?_)
    (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)))
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  have ha := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a
  obtain ⟨ε, hε, small⟩ := exists_rpow_of_eventually (minpoly.natDegree_pos ha).ne'
    (eventually_lt_nhds (show 0 < δ / max ‖a‖ 1 by positivity))
  obtain ⟨Q, hQ, deg, near⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
    (Padic.denseRange_ratCast p) (minpoly.monic ha) hε
  obtain ⟨b, hb, lt⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε (minpoly.aeval ℚ_[p] a)
    (minpoly.monic ha) (hQ.map (algebraMap ℚ ℚ_[p])) (by simp [deg]) near (IsAlgClosed.splits _)
  have alg : IsAlgebraic ℚ b := ⟨Q, hQ.ne_zero, by simpa using (mem_aroots.1 hb).2⟩
  refine ⟨b, alg.algHom (algebraMap (PadicAlgCl p) ℂ_[p]).toRatAlgHom, ?_⟩
  rw [UniformSpace.Completion.dist_eq, dist_eq_norm]
  exact lt.trans ((lt_div_iff₀ (by positivity)).1 small)

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Hilbert
