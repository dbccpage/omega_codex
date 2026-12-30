import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.StandardEntireGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.PairGroupings GeneralLinearForms.StandardEntire

theorem tensor_singleton_one₄ (a : Multiset ℂ) : ten a {1} = a := by
  unfold ten
  simp only [mul_one, Multiset.map_singleton]
  rw [show (fun z : ℂ => ({z} : Multiset ℂ)) = fun z => {id z} from rfl, Multiset.bind_singleton, Multiset.map_id]

theorem rad (H HR : ℂ → ℂ) (p s₀ : ℂ) (m : ℕ) (κ R : ℝ) (hκ : 0 ≤ κ) (hR : κ + 4 ≤ R) (hp : p.re = 1) (h0 : s₀.re = 1)
    (hH : DifferentiableOn ℂ H {s | 0 < s.re}) (hHR : DifferentiableOn ℂ HR {s | ‖s‖ < R})
    (he : ∀ s : ℂ, κ + 2 < s.re → ‖s‖ < R → H s / (s - p) ^ m = HR s / (s - s₀)) :
    ∀ s : ℂ, ‖s‖ < R → 0 < s.re → H s * (s - s₀) = HR s * (s - p) ^ m := by
  set U : Set ℂ := {s | 0 < s.re} ∩ {s | ‖s‖ < R} with hU
  have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have o2 : IsOpen {s : ℂ | ‖s‖ < R} := isOpen_lt continuous_norm continuous_const
  have oU : IsOpen U := o1.inter o2
  have cU : IsPreconnected U := by
    have c2 : Convex ℝ {s : ℂ | ‖s‖ < R} := by
      have := convex_ball (0 : ℂ) R
      rwa [show Metric.ball (0 : ℂ) R = {s : ℂ | ‖s‖ < R} by ext; simp] at this
    exact ((convex_halfSpace_re_gt 0).inter c2).isPreconnected
  have a1 : AnalyticOnNhd ℂ (fun s => H s * (s - s₀)) U :=
    DifferentiableOn.analyticOnNhd ((hH.mono Set.inter_subset_left).mul (by fun_prop)) oU
  have a2 : AnalyticOnNhd ℂ (fun s => HR s * (s - p) ^ m) U :=
    DifferentiableOn.analyticOnNhd ((hHR.mono Set.inter_subset_right).mul (by fun_prop)) oU
  have hn : ‖((κ + 3 : ℝ) : ℂ)‖ = κ + 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have z0 : ((κ + 3 : ℝ) : ℂ) ∈ U := ⟨by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith,
    by simp only [Set.mem_ofPred_eq, hn]; linarith⟩
  have ev : (fun s => H s * (s - s₀)) =ᶠ[𝓝 ((κ + 3 : ℝ) : ℂ)] fun s => HR s * (s - p) ^ m := by
    have o3 : IsOpen {s : ℂ | κ + 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [(o3.inter o2).mem_nhds ⟨by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith, z0.2⟩]
      with s hs
    have h1 : s - s₀ ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [Complex.sub_re, h0, Complex.zero_re] at this
      have := hs.1; simp only [Set.mem_ofPred_eq] at this; linarith
    have h2 : (s - p) ^ m ≠ 0 := pow_ne_zero _ fun h => by
      have := congrArg Complex.re h
      simp only [Complex.sub_re, hp, Complex.zero_re] at this
      have := hs.1; simp only [Set.mem_ofPred_eq] at this; linarith
    have := he s hs.1 hs.2
    rw [div_eq_div_iff h2 h1] at this
    exact this
  intro s h1 h2
  exact a1.eqOn_of_preconnected_of_eventuallyEq a2 cU z0 ev ⟨h2, h1⟩

theorem glue (hpat : EntireOfLocalContinuations) (H : ℂ → ℂ) (p : ℂ) (m : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (hp : p.re = 1)
    (hH : DifferentiableOn ℂ H {s | 0 < s.re})
    (hh : ∀ R : ℝ, 1 < R → ∃ (s₀ : ℂ) (HR : ℂ → ℂ), s₀.re = 1 ∧ DifferentiableOn ℂ HR {s | ‖s‖ < R} ∧
      ∀ s : ℂ, κ + 2 < s.re → ‖s‖ < R → H s / (s - p) ^ m = HR s / (s - s₀)) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s : ℂ, 0 < s.re → E s = H s := by
  refine hpat H hH fun R => ?_
  obtain ⟨s₀, HR, h0, hd, he⟩ := hh (max R (κ + 4)) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have key := rad H HR p s₀ m κ _ hκ (le_max_right _ _) hp h0 hH hd he
  have ne : ∀ s : ℂ, s.re < 1 → s - s₀ ≠ 0 := fun s hs h => by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, h0, Complex.zero_re] at this
    linarith
  refine ⟨fun s => HR s * (s - p) ^ m / (s - s₀), ?_, ?_⟩
  · refine DifferentiableOn.div (DifferentiableOn.mul (hd.mono fun s hs => lt_of_lt_of_le hs.1 (le_max_left _ _))
      (by fun_prop)) (by fun_prop) fun s hs => ne s hs.2
  · intro s h1 h2 h3
    simp only
    rw [← key s (lt_of_lt_of_le h1 (le_max_left _ _)) h2, mul_div_cancel_right₀ _ (ne s h3)]

theorem standard_entire_satakeSystemTheory : AdelicAnalysis.AdelesLocallyCompact → RankinSelbergIntegrals.St_ok0 → PairGroupings.CuspidalPairFactorData → St_c1 → St_c3 → StandardContinuationEstimate → EntireOfLocalContinuations →
    ∀ (k : Type) [Field k] [NumberField k], StandardLFunctionsContinueEntire satakeSystemTheory k := by
  intro hadl hok hpf hc1 hc3 heK hpat k _ _ S a hc
  have := hadl k
  obtain ⟨H, u, m, ⟨hm, hH, hE⟩, hP, hne⟩ := hpf satakeSystemTheory hok k S a one hc ((hok.api k).one S)
  obtain ⟨f, hf⟩ := hc
  obtain ⟨κ, hκ, hcore⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ε, 0 < ε → HasGLOneIntegralRepresentation S a κ ε := by
    rcases (Nat.succ_le_of_lt f.pos).eq_or_lt with h | h
    · exact ⟨0, le_rfl, fun ε hε => hc1 k f S a ε h.symm hf hε⟩
    · refine ⟨((f.n : ℝ) - 1) / 2, ?_, fun ε hε => hc3 k f S a ε h hf hε⟩
      have : (1 : ℝ) < f.n := by exact_mod_cast h
      linarith
  obtain ⟨E, hEd, hEH⟩ := glue hpat H (1 + u * I) m κ hκ (by simp) hH (fun R hR => by
    obtain ⟨s₀, h0, HR, hd, hp⟩ := heK k S a κ R hκ hR hcore
    refine ⟨s₀, HR, h0, hd, fun s h1 h2 => ?_⟩
    have e1 := hE s (by linarith)
    have e2 := hp s (by linarith) h2
    simp only [SatakeSystemBackground.one, tensor_singleton_one₄] at e1
    rw [← sub_sub]
    exact e1.unique e2)
  refine ⟨E, u, m, hEd, ⟨hm, hEd.differentiableOn, fun s hs => ?_⟩, hP, fun s hs => ?_⟩
  · show HasProd _ (E s / (s - 1 - u * I) ^ m)
    rw [hEH s (by linarith)]; exact hE s hs
  · rw [hEH s (by linarith)]; exact hne s hs

theorem main : AdelicAnalysis.AdelesLocallyCompact → RankinSelbergIntegrals.St_ok0 → PairGroupings.CuspidalPairFactorData → St_c1 → St_c3 → StandardContinuationEstimate → EntireOfLocalContinuations → St_ent := by
  intro hadl hok hpf hc1 hc3 heK hpat
  have h := standard_entire_satakeSystemTheory hadl hok hpf hc1 hc3 heK hpat
  refine ⟨h, fun F _ _ S f a hf => ?_⟩
  obtain ⟨H, u, m, hd, hc, hp, -⟩ := h F S a ⟨f, hf⟩
  exact ⟨H, u, m, hd, hc, hp⟩

end GeneralLinearForms.Proofs₂.StandardEntireGluing
