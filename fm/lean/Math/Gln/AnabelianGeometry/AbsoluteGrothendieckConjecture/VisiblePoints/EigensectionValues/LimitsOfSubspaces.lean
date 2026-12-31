import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.NearIdentityMatrix

namespace AbsoluteGrothendieck.W80.Span
open Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] {R : ℕ}

theorem sub_component_mem_span_erase {n : ℕ} (P : Fin n → Prop) (b : Fin n → Fin R → K) (i1 : Fin n) (l : Fin R → K)
    (h1 : ∑ r, b i1 r * l r = 1) (h0 : ∀ j, j ≠ i1 → ∑ r, b j r * l r = 0) {v : Fin R → K}
    (hv : v ∈ Submodule.span K {v | ∃ j, P j ∧ v = b j}) :
    v - (∑ r, v r * l r) • b i1 ∈ Submodule.span K {v | ∃ j, (j ≠ i1 ∧ P j) ∧ v = b j} := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, hj, rfl⟩ := hv
    by_cases e : j = i1
    · subst e
      rw [h1, one_smul, sub_self]
      exact Submodule.zero_mem _
    · rw [h0 j e, zero_smul, sub_zero]
      exact Submodule.subset_span ⟨j, ⟨e, hj⟩, rfl⟩
  | zero => simp
  | add u v _ _ hu hv =>
    convert Submodule.add_mem _ hu hv using 1
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
    abel
  | smul c v _ hv =>
    convert Submodule.smul_mem _ c hv using 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, smul_sub, mul_smul]

theorem norm_component_removal_sub_le (l0 a0 a : Fin R → K) (h1 : ∑ r, a0 r * l0 r = 1) (h0 : ∑ r, a r * l0 r = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ l v0 v : Fin R → K, (∀ r, ‖l r - l0 r‖ ≤ δ) →
      (∀ r, ‖v0 r - a0 r‖ ≤ δ) → (∀ r, ‖v r - a r‖ ≤ δ) → ∑ r, v0 r * l r ≠ 0 ∧
      ∀ r, ‖(v - ((∑ r, v r * l r) / ∑ r, v0 r * l r) • v0) r - a r‖ ≤ ε := by
  have c1 : Continuous fun q : (Fin R → K) × (Fin R → K) × (Fin R → K) => ∑ r, q.2.1 r * q.1 r := by fun_prop
  have c2 : Continuous fun q : (Fin R → K) × (Fin R → K) × (Fin R → K) => ∑ r, q.2.2 r * q.1 r := by fun_prop
  have n1 : (fun q : (Fin R → K) × (Fin R → K) × (Fin R → K) => ∑ r, q.2.1 r * q.1 r) (l0, a0, a) ≠ 0 := by
    simp only [h1]; exact one_ne_zero
  have c3 : ContinuousAt (fun q : (Fin R → K) × (Fin R → K) × (Fin R → K) =>
      q.2.2 - ((∑ r, q.2.2 r * q.1 r) / ∑ r, q.2.1 r * q.1 r) • q.2.1) (l0, a0, a) :=
    continuous_snd.snd.continuousAt.sub ((c2.continuousAt.div c1.continuousAt n1).smul
      continuous_snd.fst.continuousAt)
  have e1 := c1.continuousAt.eventually_ne n1
  have e2 := c3.eventually (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (e1.and e2)
  refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun l v0 v a1 a2 a3 => ?_⟩
  have d : ∀ x y : Fin R → K, (∀ r, ‖x r - y r‖ ≤ min δ ε) → dist x y ≤ δ := fun x y hxy =>
    (dist_pi_le_iff hδ.le).mpr fun r => by rw [dist_eq_norm]; exact (hxy r).trans (min_le_left _ _)
  obtain ⟨b1, b2⟩ := @h (l, v0, v) (by
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨d _ _ a1, d _ _ a2, d _ _ a3⟩)
  refine ⟨b1, fun r => ?_⟩
  simp only [h0, zero_div, zero_smul, sub_zero] at b2
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist _ _ r).trans b2

def isLimitOfSubspaces (U : ℕ → Submodule K (Fin R → K)) (a : Fin R → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ v ∈ U N, ∀ r, ‖v r - a r‖ ≤ ε

theorem isLimitOfSubspaces_zero (U : ℕ → Submodule K (Fin R → K)) : isLimitOfSubspaces U 0 := fun ε hε =>
  Eventually.of_forall fun N => ⟨0, (U N).zero_mem, fun r => by simpa using hε.le⟩

theorem isLimitOfSubspaces_add {U : ℕ → Submodule K (Fin R → K)} {a b : Fin R → K} (ha : isLimitOfSubspaces U a) (hb : isLimitOfSubspaces U b) :
    isLimitOfSubspaces U (a + b) := fun ε hε => by
  filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with N ⟨u, hu, h1⟩ ⟨v, hv, h2⟩
  refine ⟨u + v, (U N).add_mem hu hv, fun r => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [h1 r, h2 r])

theorem isLimitOfSubspaces_smul {U : ℕ → Submodule K (Fin R → K)} {a : Fin R → K} (c : K) (ha : isLimitOfSubspaces U a) :
    isLimitOfSubspaces U (c • a) := fun ε hε => by
  have hc : 0 < ‖c‖ + 1 := by positivity
  filter_upwards [ha _ (div_pos hε hc)] with N ⟨u, hu, h1⟩
  refine ⟨c • u, (U N).smul_mem c hu, fun r => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul]
  have := (le_div_iff₀ hc).mp (h1 r)
  nlinarith [norm_nonneg (u r - a r)]

end
end AbsoluteGrothendieck.W80.Span
