import Gln.ForMathlib.Complements

namespace Science.SixExponentials

private lemma exists_eq_prod_mul (S : Finset ℂ) : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → (∀ s ∈ S, f s = 0) →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, f z = (∏ s ∈ S, (z - s)) * g z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun {f} hf _ => ⟨f, hf, by simp⟩
  | insert a S ha ih =>
    intro f hf h0
    have hd : Differentiable ℂ (dslope f a) := by
      rw [← differentiableOn_univ] at hf ⊢
      exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hf
    have hfa : f a = 0 := h0 a (Finset.mem_insert_self _ _)
    have he : ∀ z, f z = (z - a) * dslope f a z := fun z => by
      have := sub_smul_dslope f a z
      rw [smul_eq_mul, hfa, sub_zero] at this
      exact this.symm
    obtain ⟨g, hg, hfg⟩ := ih hd fun s hs => by
      have h1 := h0 s (Finset.mem_insert_of_mem hs)
      rw [he s] at h1
      refine (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 ?_)
      rintro rfl
      exact ha hs
    exact ⟨g, hg, fun z => by rw [he z, hfg z, Finset.prod_insert ha, mul_assoc]⟩

theorem norm_le_of_forall_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (S : Finset ℂ)
    {r R B : ℝ} (hrR : r < R) (hS : ∀ s ∈ S, ‖s‖ ≤ r ∧ f s = 0)
    (hB : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖f w‖ ≤ B * (2 * r / (R - r)) ^ S.card := by
  obtain ⟨g, hg, hfg⟩ := exists_eq_prod_mul S hf fun s hs => (hS s hs).2
  have hr : 0 ≤ r := (norm_nonneg w).trans hw
  have hR : 0 < R := hr.trans_lt hrR
  have hpos : 0 < (R - r) ^ S.card := pow_pos (sub_pos.2 hrR) _
  have hgB : ‖g w‖ ≤ B / (R - r) ^ S.card := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 R)
      Metric.isBounded_ball hg.diffContOnCl (fun z hz => ?_) ?_
    · rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hz
      rw [le_div_iff₀ hpos]
      refine le_trans ?_ (hB z hz)
      rw [hfg z, norm_mul, mul_comm, norm_prod, ← Finset.prod_const]
      gcongr with s hs
      have := norm_sub_norm_le z s
      linarith [(hS s hs).1]
    · exact subset_closure (by simpa using hw.trans_lt hrR)
  calc ‖f w‖ = (∏ s ∈ S, ‖w - s‖) * ‖g w‖ := by rw [hfg w, norm_mul, norm_prod]
    _ ≤ (∏ _s ∈ S, (2 * r)) * (B / (R - r) ^ S.card) := by
      gcongr with s hs
      have := norm_sub_le w s
      linarith [(hS s hs).1]
    _ = _ := by rw [Finset.prod_const, div_pow]; ring

end Science.SixExponentials
