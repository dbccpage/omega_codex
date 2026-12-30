import Mathlib

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
  {V : Type} [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V] [FiniteDimensional K V]

theorem r2_step (W : Submodule K V) (hW : W ≠ ⊤) {c : ℝ} (hc : 1 < c) :
    ∃ u : V, u ∉ W ∧ ∀ w ∈ W, ∀ t : K, ‖w‖ ≤ c * ‖w + t • u‖ := by
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 ∉ W := by
    by_contra h
    push Not at h
    exact hW (eq_top_iff.2 fun x _ => h x)
  have hcl : IsClosed (W : Set V) := W.closed_of_finiteDimensional
  have hd : 0 < Metric.infDist u0 (W : Set V) := (hcl.notMem_iff_infDist_pos ⟨0, W.zero_mem⟩).1 hu0
  obtain ⟨w0, hw0, hlt⟩ := (Metric.infDist_lt_iff (x := u0) (s := (W : Set V))
    (r := c * Metric.infDist u0 (W : Set V)) ⟨0, W.zero_mem⟩).1 (by nlinarith)
  rw [dist_eq_norm] at hlt
  refine ⟨u0 - w0, fun h => hu0 (by simpa using W.add_mem h hw0), fun w hw t => ?_⟩
  have key : ‖t • (u0 - w0)‖ ≤ c * ‖w + t • (u0 - w0)‖ := by
    by_cases ht : t = 0
    · subst ht; simp; positivity
    have h1 : Metric.infDist u0 (W : Set V) ≤ ‖u0 - (w0 - t⁻¹ • w)‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (W.sub_mem hw0 (W.smul_mem _ hw))
    have h2 : w + t • (u0 - w0) = t • (u0 - (w0 - t⁻¹ • w)) := by
      rw [smul_sub t u0 (w0 - t⁻¹ • w), smul_sub t w0, smul_smul, mul_inv_cancel₀ ht, one_smul, smul_sub]
      abel
    rw [h2, norm_smul, norm_smul]
    have := norm_nonneg t
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ c)]
  have e : w = (w + t • (u0 - w0)) + -(t • (u0 - w0)) := by abel
  calc ‖w‖ = ‖(w + t • (u0 - w0)) + -(t • (u0 - w0))‖ := by rw [← e]
    _ ≤ max ‖w + t • (u0 - w0)‖ ‖-(t • (u0 - w0))‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * ‖w + t • (u0 - w0)‖ := max_le (by nlinarith [norm_nonneg (w + t • (u0 - w0))])
        (by rwa [norm_neg])

theorem r2_proj_aux (n : ℕ) : ∀ (W : Submodule K V), Module.finrank K V ≤ Module.finrank K W + n →
    ∀ c : ℝ, 1 < c → ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ (∀ w ∈ W, P w = w) ∧ ∀ x, ‖P x‖ ≤ c * ‖x‖ := by
  induction n with
  | zero =>
    intro W hW c hc
    have : W = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm W.finrank_le (by simpa using hW))
    subst this
    exact ⟨LinearMap.id, fun _ => trivial, fun _ _ => rfl, fun x => by
      simp only [LinearMap.id_apply]; nlinarith [norm_nonneg x]⟩
  | succ n ih =>
    intro W hW c hc
    by_cases hT : W = ⊤
    · subst hT
      exact ⟨LinearMap.id, fun _ => trivial, fun _ _ => rfl, fun x => by
        simp only [LinearMap.id_apply]; nlinarith [norm_nonneg x]⟩
    have hs : 1 < Real.sqrt c := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one hc
    obtain ⟨u, hu, hb⟩ := r2_step W hT hs
    have hlt : W < W ⊔ Submodule.span K {u} := by
      refine lt_of_le_of_ne le_sup_left fun h => hu ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    have hfr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨P', h1, h2, h3⟩ := ih (W ⊔ Submodule.span K {u}) (by omega) _ hs
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hu
    set g : V →ₗ[K] K := (f u)⁻¹ • f with hg
    have hgu : g u = 1 := by simp [hg, inv_mul_cancel₀ hf1]
    have hgW : ∀ w ∈ W, g w = 0 := fun w hw => by
      have : f w = 0 := hf2 hw
      simp [hg, this]
    have hdec : ∀ x, ∃ w ∈ W, ∃ t : K, P' x = w + t • u ∧ P' x - g (P' x) • u = w := by
      intro x
      obtain ⟨w, hw, z, hz, hx⟩ := Submodule.mem_sup.1 (h1 x)
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      refine ⟨w, hw, t, hx.symm, ?_⟩
      rw [← hx, map_add, map_smul, hgW w hw, hgu]
      simp
    refine ⟨P' - (g.comp P').smulRight u, fun x => ?_, fun w hw => ?_, fun x => ?_⟩
    · obtain ⟨w, hw, t, -, h⟩ := hdec x
      simpa [h] using hw
    · simp [h2 w (Submodule.mem_sup_left hw), hgW w hw]
    · obtain ⟨w, hw, t, h0, h⟩ := hdec x
      have e : (P' - (g.comp P').smulRight u) x = w := by simpa using h
      rw [e]
      calc ‖w‖ ≤ Real.sqrt c * ‖w + t • u‖ := hb w hw t
        _ = Real.sqrt c * ‖P' x‖ := by rw [h0]
        _ ≤ Real.sqrt c * (Real.sqrt c * ‖x‖) := mul_le_mul_of_nonneg_left (h3 x) (by linarith)
        _ = c * ‖x‖ := by rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]

theorem r2_proj (W : Submodule K V) {c : ℝ} (hc : 1 < c) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ (∀ w ∈ W, P w = w) ∧ ∀ x, ‖P x‖ ≤ c * ‖x‖ :=
  r2_proj_aux (Module.finrank K V) W (Nat.le_add_left _ _) c hc

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2
