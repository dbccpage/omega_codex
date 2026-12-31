import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Rueckert

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Bautin
open Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ} {f : ℂ → ℂ}

theorem le_analyticOrderAt_of_isBigO (hf : AnalyticAt ℂ f 0) (h : f =O[𝓝 0] (· ^ N)) :
    N ≤ analyticOrderAt f 0 := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  obtain ⟨u, hu, hu₀, e⟩ := hf.analyticOrderAt_eq_natCast.1 hm.symm
  have := (h.trans_isLittleO (isLittleO_pow_pow (m := m) (by simpa [← hm] using hlt))).tendsto_div_nhds_zero
  refine hu₀ (tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0)
    (hu.continuousAt.mono_left nhdsWithin_le_nhds) (this.mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs (hs₀ : s ≠ 0)
  simp [hs, hs₀]

theorem analyticOrderAt_eq_top_of_ode {h : Fin N → ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hh : ∀ j, AnalyticAt ℂ (h j) 0) (e : deriv^[N] f =ᶠ[𝓝 0] ∑ j, h j * deriv^[j] f)
    (hN : N ≤ analyticOrderAt f 0) : analyticOrderAt f 0 = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hm, Nat.cast_le] at hN
  have hord (k) (hk : k ≤ m) : analyticOrderAt (deriv^[k] f) 0 = (m - k : ℕ) := by
    rcases eq_or_ne k 0 with rfl | hk₀
    · exact hm.symm
    · exact analyticOrderAt_iterated_deriv hf hm (by omega) hk
  refine (hord N hN).not_gt ?_
  rw [analyticOrderAt_congr e]
  refine Finset.sum_induction _ (fun u : ℂ → ℂ => (m - N : ℕ) < analyticOrderAt u 0)
    (fun _ _ ha hb => (lt_min ha hb).trans_le le_analyticOrderAt_add) ?_ fun j _ => ?_
  · rw [Pi.zero_def, analyticOrderAt_eq_top.2 (.of_forall fun _ => rfl)]
    exact WithTop.coe_lt_top _
  · rw [analyticOrderAt_mul (hh j) (hf.iterated_deriv j), hord j (by omega)]
    exact (Nat.cast_lt.2 (by omega)).trans_le le_add_self

theorem analyticAt_partial {F : E × ℂ → ℂ} {p : E × ℂ} (hF : AnalyticAt ℂ F p) (n : ℕ) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv^[n] (fun s => F (p.1, s)) p.2) p := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _).comp ih.fderiv).congr ?_
    filter_upwards [ih.eventually_analyticAt] with ⟨w, s⟩ h
    rw [Function.iterate_succ_apply']
    exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s w).prodMk (hasDerivAt_id s))).deriv.symm

theorem exists_bound [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {w₀ : E} (hF : AnalyticAt ℂ F (w₀, 0)) :
    ∃ N : ℕ, ∀ᶠ w in 𝓝 w₀, (fun s => F (w, s)) =O[𝓝 0] (· ^ N) → ∀ᶠ s in 𝓝 0, F (w, s) = 0 := by
  obtain ⟨N, h, hh, e⟩ := Rueckert.exists_eq_sum (analyticAt_partial hF)
  refine ⟨N, ?_⟩
  filter_upwards [hF.eventually_analyticAt.curry_nhds, e.curry_nhds,
    (eventually_all.2 fun j => (hh j).eventually_analyticAt).curry_nhds] with w hF e hh hO
  have hF := hF.self_of_nhds.curry_right
  exact analyticOrderAt_eq_top.1 (analyticOrderAt_eq_top_of_ode hF (fun j => (hh.self_of_nhds j).curry_right)
    (e.mono fun s hs => by simpa using hs) (le_analyticOrderAt_of_isBigO hF hO))

end MainClauses.AnabelianReciprocity.Forms.Hecke.Bautin
