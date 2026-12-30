import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.StableComplementStatements

noncomputable section
namespace ProPGrothendieck.StableComplement
open Submodule
variable {p : ℕ} [Fact p.Prime]
theorem exists_common_point_of_balls (f : ℂ_[p] →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ w : f.domain, ‖f w‖ ≤ ‖(w : ℂ_[p])‖) (y : ℂ_[p]) : ∃ c : ℚ_[p], ∀ w : f.domain, ‖c - f w‖ ≤ ‖y - w‖ := by
  have sub : ∀ w w' : f.domain, ‖y - w‖ ≤ ‖y - w'‖ → Metric.closedBall (f w) ‖y - w‖ ⊆ Metric.closedBall (f w') ‖y - w'‖ := fun w w' h c m => by
    rw [mem_closedBall_iff_norm] at m ⊢
    have a : ‖f w - f w'‖ ≤ ‖y - w'‖ := by
      rw [← f.map_sub]
      refine (hf _).trans ?_
      rw [AddSubgroupClass.coe_sub, show (w : ℂ_[p]) - w' = (y - w') + -(y - w) by abel]
      exact (PadicComplex.isNonarchimedean p _ _).trans (max_le le_rfl (by rw [norm_neg]; exact h))
    rw [show c - f w' = (c - f w) + (f w - f w') by abel]
    exact (Padic.nonarchimedean _ _).trans (max_le (m.trans h) a)
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun w : f.domain => Metric.closedBall (f w) ‖y - w‖)
    (fun w w' => (le_total ‖y - w‖ ‖y - w'‖).elim (fun h => ⟨w, subset_rfl, sub w w' h⟩) fun h => ⟨w', sub w' w h, subset_rfl⟩)
    (fun w => ⟨f w, Metric.mem_closedBall_self (norm_nonneg _)⟩) (fun w => isCompact_closedBall _ _) fun w => Metric.isClosed_closedBall
  exact ⟨c, fun w => mem_closedBall_iff_norm.1 (Set.mem_iInter.1 hc w)⟩
theorem exists_lt_norm_le_extension (f : ℂ_[p] →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ w : f.domain, ‖f w‖ ≤ ‖(w : ℂ_[p])‖) (hd : f.domain ≠ ⊤) : ∃ g, f < g ∧ ∀ w : g.domain, ‖g w‖ ≤ ‖(w : ℂ_[p])‖ := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ ⊤, y ∉ f.domain := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hd)
  obtain ⟨c, hc⟩ := exists_common_point_of_balls f hf y
  refine ⟨f.supSpanSingleton y c hy, ?_, ?_⟩
  · refine lt_iff_le_not_ge.2 ⟨f.left_le_sup _ _, fun H => ?_⟩
    replace H := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, span_le, Set.singleton_subset_iff] at H
    exact hy H.2
  · rintro ⟨z, hz⟩
    rcases mem_sup.1 hz with ⟨x, hx, y', hy', rfl⟩
    rcases mem_span_singleton.1 hy' with ⟨r, rfl⟩
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    by_cases r0 : r = 0
    · subst r0
      simpa using hf ⟨x, hx⟩
    · have := hc (-(r⁻¹ • ⟨x, hx⟩))
      rw [f.map_neg, f.map_smul, sub_neg_eq_add] at this
      simp only [NegMemClass.coe_neg, SetLike.mk_smul_mk, sub_neg_eq_add] at this
      show _ ≤ ‖x + r • y‖
      rw [show f ⟨x, hx⟩ + r • c = r • (c + r⁻¹ • f ⟨x, hx⟩) by rw [smul_add, smul_smul, mul_inv_cancel₀ r0, one_smul, add_comm],
        show x + r • y = r • (y + r⁻¹ • x) by rw [smul_add, smul_smul, mul_inv_cancel₀ r0, one_smul, add_comm], norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
theorem exists_extension_domain_top_norm_le (f : ℂ_[p] →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ w : f.domain, ‖f w‖ ≤ ‖(w : ℂ_[p])‖) : ∃ g ≥ f, g.domain = ⊤ ∧ ∀ w : g.domain, ‖g w‖ ≤ ‖(w : ℂ_[p])‖ := by
  set S := {g : ℂ_[p] →ₗ.[ℚ_[p]] ℚ_[p] | ∀ w : g.domain, ‖g w‖ ≤ ‖(w : ℂ_[p])‖}
  have hSc : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs ch y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := ch.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ => LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) := directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨g, hgc, rfl⟩, hgx⟩
    have : g ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hgc
    rw [← this.2 (x := ⟨x, hgx⟩) rfl]
    exact hcs hgc ⟨x, hgx⟩
  obtain ⟨q, hpq, hqs, hq⟩ := zorn_le_nonempty₀ S hSc f hf
  refine ⟨q, hpq, by_contra fun n => ?_, hqs⟩
  obtain ⟨r, hqr, hr⟩ := exists_lt_norm_le_extension q hqs n
  exact hqr.not_ge (hq hr hqr.le)
theorem exists_continuous_functional_ne_zero (x : ℂ_[p]) (x0 : x ≠ 0) : ∃ l : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p], Continuous l ∧ l x ≠ 0 := by
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt ℚ_[p] (norm_pos_iff.2 x0)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ_[p] →ₗ.[ℚ_[p]] ℚ_[p], f.domain = span ℚ_[p] {x} ∧ ∀ (r : ℚ_[p]) h, f ⟨r • x, h⟩ = r • c :=
    ⟨LinearPMap.mkSpanSingleton x c x0, rfl, fun r h => LinearPMap.mkSpanSingleton'_apply _ _ _ _ _⟩
  have hf : ∀ w : f.domain, ‖f w‖ ≤ ‖(w : ℂ_[p])‖ := by
    rintro ⟨w, hw⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 (f1.le hw)
    rw [f2, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left c1.le (norm_nonneg _)
  obtain ⟨g, le, top, hg⟩ := exists_extension_domain_top_norm_le f hf
  refine ⟨g.toFun ∘ₗ ((LinearEquiv.ofTop g.domain top).symm : ℂ_[p] →ₗ[ℚ_[p]] g.domain), AddMonoidHomClass.continuous_of_bound _ 1 fun y => ?_, ?_⟩
  · rw [one_mul]
    exact hg _
  · have := le.2 (x := ⟨(1 : ℚ_[p]) • x, f1.ge (smul_mem _ _ (mem_span_singleton_self x))⟩) (y := (LinearEquiv.ofTop g.domain top).symm x) (one_smul _ _)
    rw [f2, one_smul] at this
    exact fun o => norm_pos_iff.1 c0 (this.trans o)
end ProPGrothendieck.StableComplement
