import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open Filter Topology

variable {K V : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]

def partialFunctionalNormLe (f : V →ₗ.[K] K) : Prop := ∀ x : f.domain, ‖f x‖ ≤ ‖(x : V)‖

theorem ultrametric_norm_sub_le_max₂ (x y : V) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

theorem hahn_banach_exists_value {q : ℝ} (hq : 1 < q) (hdisc : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = q ^ n)
    (f : V →ₗ.[K] K) (hf : partialFunctionalNormLe f) (v : V) :
    ∃ a : K, ∀ w : f.domain, ‖a + f w‖ ≤ ‖v + (w : V)‖ := by
  have hdiff : ∀ w w' : f.domain, ‖f w - f w'‖ ≤ max ‖v + (w : V)‖ ‖v + (w' : V)‖ := by
    intro w w'
    rw [← f.map_sub]
    refine (hf (w - w')).trans ?_
    have : ((w - w' : f.domain) : V) = (v + (w : V)) - (v + (w' : V)) := by
      simp only [Submodule.coe_sub]; abel
    rw [this]
    exact ultrametric_norm_sub_le_max₂ _ _
  by_cases hA : ∀ ε > 0, ∃ w : f.domain, ‖v + (w : V)‖ < ε
  · choose w hw using fun n : ℕ => hA (1 / ((n : ℝ) + 1)) (by positivity)
    have hR0 : Tendsto (fun n => ‖v + (w n : V)‖) atTop (𝓝 0) :=
      squeeze_zero (fun n => norm_nonneg _) (fun n => (hw n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hcs : CauchySeq (fun n => -f (w n)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm, neg_sub_neg]
      refine lt_of_le_of_lt (hdiff (w N) (w n)) (max_lt (hw N |>.trans hN) ?_)
      refine (hw n).trans (lt_of_le_of_lt ?_ hN)
      gcongr
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨a, fun w' => ?_⟩
    have hlim : Tendsto (fun n => ‖v + (w' : V)‖ + ‖a - -f (w n)‖ + ‖v + (w n : V)‖) atTop
        (𝓝 (‖v + (w' : V)‖ + 0 + 0)) := by
      refine (tendsto_const_nhds.add ?_).add hR0
      have := (tendsto_const_nhds (x := a)).sub ha
      simpa using this.norm
    rw [add_zero, add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have h1 : a + f w' = (a - -f (w n)) + (f w' - f (w n)) := by ring
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · linarith [norm_nonneg (v + (w' : V)), norm_nonneg (v + (w n : V))]
    · refine (hdiff w' (w n)).trans (max_le ?_ ?_) <;>
        linarith [norm_nonneg (v + (w' : V)), norm_nonneg (v + (w n : V)), norm_nonneg (a - -f (w n))]
  · push Not at hA
    obtain ⟨ε, hε, hεw⟩ := hA
    set m := ⨅ w : f.domain, ‖v + (w : V)‖ with hm
    have hbdd : BddBelow (Set.range fun w : f.domain => ‖v + (w : V)‖) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    have hmε : ε ≤ m := le_ciInf hεw
    have hmpos : 0 < m := hε.trans_le hmε
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hmpos hq
    obtain ⟨w0, hw0⟩ := exists_lt_of_ciInf_lt hk2
    refine ⟨-f w0, fun w => ?_⟩
    have hmw : m ≤ ‖v + (w : V)‖ := ciInf_le hbdd w
    rw [neg_add_eq_sub]
    by_cases hle : ‖v + (w0 : V)‖ ≤ ‖v + (w : V)‖
    · exact (hdiff w w0).trans (max_le le_rfl hle)
    · push Not at hle
      have hx : ‖f w - f w0‖ ≤ ‖v + (w0 : V)‖ := (hdiff w w0).trans (max_le hle.le le_rfl)
      by_cases hx0 : f w - f w0 = 0
      · rw [hx0, norm_zero]; exact norm_nonneg _
      obtain ⟨n, hn⟩ := hdisc _ hx0
      have hnk : n < k + 1 := by
        rw [← zpow_lt_zpow_iff_right₀ hq, ← hn]
        exact lt_of_le_of_lt hx hw0
      calc ‖f w - f w0‖ = q ^ n := hn
        _ ≤ q ^ k := zpow_le_zpow_right₀ hq.le (by omega)
        _ ≤ m := hk1
        _ ≤ _ := hmw

theorem hahn_banach_extend_one_vector {q : ℝ} (hq : 1 < q) (hdisc : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = q ^ n)
    (f : V →ₗ.[K] K) (hf : partialFunctionalNormLe f) (v : V) (hv : v ∉ f.domain) :
    ∃ g : V →ₗ.[K] K, f < g ∧ partialFunctionalNormLe g := by
  obtain ⟨a, ha⟩ := hahn_banach_exists_value hq hdisc f hf v
  refine ⟨f.supSpanSingleton v a hv, ?_, ?_⟩
  · refine lt_iff_le_not_ge.2 ⟨f.left_le_sup _ _, fun H => ?_⟩
    replace H := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, Submodule.span_le,
      Set.singleton_subset_iff] at H
    exact hv H.2
  · rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.1 hz with ⟨x, hx, y', hy', rfl⟩
    rcases Submodule.mem_span_singleton.1 hy' with ⟨c, rfl⟩
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx]
    simp only [RingHom.id_apply]
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, add_zero]
      exact hf ⟨x, hx⟩
    · have h1 := ha (c⁻¹ • ⟨x, hx⟩)
      rw [f.map_smul, smul_eq_mul] at h1
      have e1 : f ⟨x, hx⟩ + c • a = c * (a + c⁻¹ * f ⟨x, hx⟩) := by
        rw [smul_eq_mul]; field_simp; ring
      have e2 : x + c • v = c • (v + ((c⁻¹ • (⟨x, hx⟩ : f.domain) : f.domain) : V)) := by
        simp only [Submodule.coe_smul, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]; abel
      rw [e1, e2, norm_mul, norm_smul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

theorem hahn_banach_discrete_valuation {q : ℝ} (hq : 1 < q) (hdisc : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = q ^ n)
    (f : V →ₗ.[K] K) (hf : partialFunctionalNormLe f) :
    ∃ g : V →ₗ[K] K, (∀ x : f.domain, g x = f x) ∧ ∀ x, ‖g x‖ ≤ ‖x‖ := by
  set S := {p : V →ₗ.[K] K | partialFunctionalNormLe p}
  have hSc : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ => LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨g, hgc, rfl⟩, hgx⟩
    have : g ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hgc
    have h2 := hcs hgc ⟨x, hgx⟩
    have h3 : g ⟨x, hgx⟩ = LinearPMap.sSup c hcd ⟨x, hx⟩ := this.2 rfl
    rw [← h3]; exact h2
  obtain ⟨g, hfg, hgS, hg⟩ := zorn_le_nonempty₀ S hSc f hf
  have htop : g.domain = ⊤ := by
    by_contra hne
    obtain ⟨v, -, hv⟩ : ∃ v ∈ (⊤ : Submodule K V), v ∉ g.domain :=
      SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
    obtain ⟨g', hgg', hg'S⟩ := hahn_banach_extend_one_vector hq hdisc g hgS v hv
    exact hgg'.ne' (hg hg'S hgg'.le |>.antisymm hgg'.le)
  refine ⟨g.toFun.comp (LinearEquiv.ofTop _ htop).symm.toLinearMap, fun x => ?_, fun x => ?_⟩
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    exact (hfg.2 (by simp [LinearEquiv.ofTop_symm_apply])).symm
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have := hgS ((LinearEquiv.ofTop _ htop).symm x)
    simpa [LinearEquiv.ofTop_symm_apply] using this

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
