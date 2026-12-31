import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Nonvanishing.OnTheLine

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas

variable {k : Type} [Field k] [NumberField k]

theorem caseII (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (hlog : St_log) (hlp : St_lp) (hpos : St_pos1) (S : Finset (Pl k)) (a b : Sys k)
    (n m : ℕ) (hn : 0 < n) (na : Nice S a n) (nb : Nice S b m) (hA : Cv S (TT a a)) (hB : Cv S (TT b b)) (Ha Hb : ℂ → ℂ)
    (sa : Self S a Ha) (sb : Self S b Hb) (H₀ : ℂ → ℂ) (s₀ : ℂ) (σ₀ : ℝ) (hs₀ : s₀.re = 1) (hσ : 1 ≤ σ₀)
    (dH : DifferentiableOn ℂ H₀ {s | 0 < s.re})
    (pr : ∀ s : ℂ, σ₀ < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (TT a b v) (qs v.1 s))⁻¹) (H₀ s / (s - s₀)))
    (h0 : H₀ s₀ = 0) :
    DifferentiableOn ℂ (dslope H₀ s₀) {s | 0 < s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → dslope H₀ s₀ s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → dslope H₀ s₀ s = exp (Lam S (TT a b) s) := by
  have cv := CvM h1 hp S a b hA hB
  have d1 : DifferentiableOn ℂ (dslope H₀ s₀) {s | 0 < s.re} :=
    (differentiableOn_dslope (half_open.mem_nhds (by show 0 < s₀.re; rw [hs₀]; exact one_pos))).2 dH
  have o1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have val : ∀ s : ℂ, 1 < s.re → dslope H₀ s₀ s = H₀ s / (s - s₀) := fun s hs => by
    have : s ≠ s₀ := fun h => by rw [h, hs₀] at hs; exact lt_irrefl _ hs
    rw [dslope_of_ne _ this, slope_def_field, h0, sub_zero]
  have key : ∀ s : ℂ, 1 < s.re → dslope H₀ s₀ s = exp (Lam S (TT a b) s) := by
    have a1 : AnalyticOnNhd ℂ (dslope H₀ s₀) {s : ℂ | 1 < s.re} :=
      (d1.mono fun s (hs : 1 < s.re) => show 0 < s.re by linarith).analyticOnNhd o1
    have a2 : AnalyticOnNhd ℂ (fun s => exp (Lam S (TT a b) s)) {s : ℂ | 1 < s.re} :=
      (Lam_diff hlog S _ cv).cexp.analyticOnNhd o1
    have hz : ((σ₀ + 1 : ℝ) : ℂ) ∈ {s : ℂ | 1 < s.re} := by show 1 < ((σ₀ + 1 : ℝ) : ℂ).re; rw [ofReal_re]; linarith
    have ev : dslope H₀ s₀ =ᶠ[𝓝 ((σ₀ + 1 : ℝ) : ℂ)] fun s => exp (Lam S (TT a b) s) := by
      have : {s : ℂ | σ₀ < s.re} ∈ 𝓝 ((σ₀ + 1 : ℝ) : ℂ) :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by show σ₀ < ((σ₀ + 1 : ℝ) : ℂ).re; rw [ofReal_re]; linarith)
      filter_upwards [this] with s hs
      have hs : σ₀ < s.re := hs
      rw [val s (by linarith)]
      exact (pr s hs).unique (Lam_prod hlog S _ cv s (by linarith))
    exact fun s hs => a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_halfSpace_re_gt 1).isPreconnected hz ev hs
  refine ⟨d1, fun s hs => ?_, key⟩
  rcases hs.lt_or_eq with hs | hs
  · rw [key s hs]; exact exp_ne_zero _
  · have := ne_zero_on_line_one h1 hp hlog hlp hpos S a b n m hn na nb hA hB Ha Hb sa sb (dslope H₀ s₀) {s | 0 < s.re} s.im half_open d1
      (fun x hx => by simpa using hx) (fun x hx => key _ (by simpa using hx))
    rwa [← on_line s hs.symm] at this

theorem normPower_ne_zero (h1 : NumberFieldPlaces.St_q1) (v : Pl k) (s : ℂ) : qs v s ≠ 0 := by
  unfold qs
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => (q_pos h1 v).ne' (by exact_mod_cast h.1)

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.ConjugateFormExists → EulerProductPoles.St_ps → EulerProductPoles.AllFieldsEulerProductRules → St_patch → St_I0 → St_log → St_lp → St_pos1 → St_self →
    SatakeTheoryBasicProperties → St_G3 := by
  intro h1 hcj hp _ hpatch hI0 hlog hlp hpos hself hapi k _ _ f g S a b pf pg
  have api := hapi k
  have ca : satakeSystemTheory.Cusp S a := ⟨f, pf⟩
  have cb : satakeSystemTheory.Cusp S b := ⟨g, pg⟩
  obtain ⟨n, hn, na⟩ := nice_of h1 api S a ca
  obtain ⟨m, -, nb⟩ := nice_of h1 api S b cb
  obtain ⟨hA, Ha, sa⟩ := hself k S a ca
  obtain ⟨hB, Hb, sb⟩ := hself k S b cb
  have cv := CvM h1 hp S a b hA hB
  by_cases hu : ∃ u : ℝ, ∀ v ∉ S, b v = (a v).map (· * qs v (u * I))
  · obtain ⟨u, hu⟩ := hu
    obtain ⟨d, nz, key⟩ := caseI h1 hp hlog hlp hpos S a b n m hn na nb hA hB Ha Hb sa sb u hu
    exact ⟨_, d, nz, Or.inl ⟨u, hu, euler_of hlog api S a b cb cv _ key⟩⟩
  · obtain ⟨g', hg'⟩ := hcj k g
    obtain ⟨S₀, hI⟩ := hI0 k
    obtain ⟨u, σ₀, hσ, hG⟩ := hI f g' S a (cj b) trivial pf (fun v hv => hg' v _ (pg v hv))
    obtain ⟨H₀, dH, pr, hP, -⟩ := hpatch k S (fun v Y => eulerFactorPolynomial (ten (a v) (cj b v)) ((fun _ : Pl k => (1 : ℂ)) v * Y)) (1 + u * I) σ₀
      (∀ v ∉ S, a v = (cj b v).map fun z => (qs v (u * I))⁻¹ / (fun _ : Pl k => (1 : ℂ)) v / z) (by simp) hσ (fun R hR => by
        obtain ⟨C, hC⟩ := hG 1 R one_pos hR
        exact ⟨_, hC S subset_rfl Finset.inter_subset_left 1 (fun _ => 1)
          ⟨continuous_const, fun z => by simp, fun x => rfl⟩ (by simp) (fun v _ t j _ => by simp)⟩)
    have h0 : H₀ (1 + u * I) = 0 := by
      by_contra hne
      refine hu ⟨u, fun v hv => ?_⟩
      rw [hP hne v hv, cj, ← (api.uni S b cb v hv).1, Multiset.map_map, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (b v)]
      refine Multiset.map_congr rfl fun z _ => ?_
      have := normPower_ne_zero h1 v (u * I)
      simp only [Function.comp, id, div_one, div_inv_eq_mul]
      field_simp
    obtain ⟨d, nz, key⟩ := caseII h1 hp hlog hlp hpos S a b n m hn na nb hA hB Ha Hb sa sb H₀ (1 + u * I) σ₀ (by simp) hσ dH
      (fun s hs => by have := pr s hs; simp only [one_mul] at this; exact this) h0
    exact ⟨_, d, nz, Or.inr ⟨hu, euler_of hlog api S a b cb cv _ key⟩⟩

end GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
