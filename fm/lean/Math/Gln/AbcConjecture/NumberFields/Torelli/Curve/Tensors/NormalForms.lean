import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.IdentityTheorem

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem basic_exists_root {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c) (hgc : g c ≠ 0) {m : ℤ} (h0 : m ≠ 0) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k c ∧ k c ≠ 0 ∧ ∀ᶠ u in 𝓝 c, k u ^ m = g u := by
  set k : ℂ → ℂ := fun u => exp ((log (g c) + log (g u / g c)) / m)
  have h1 : AnalyticAt ℂ (fun u => log (g u / g c)) c := by
    have hs : g c / g c ∈ slitPlane := by rw [div_self hgc]; exact one_mem_slitPlane
    exact (analyticAt_clog hs).comp (f := fun u => g u / g c) hg.div_const
  refine ⟨k, ?_, exp_ne_zero _, ?_⟩
  · exact ((analyticAt_const.add h1).div_const).cexp
  · filter_upwards [hg.continuousAt.eventually_ne hgc] with u hu
    simp only [k]
    rw [← exp_int_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 h0), exp_add, exp_log hgc,
      exp_log (div_ne_zero hu hgc)]
    field_simp

theorem exists_param_zpow {x : S.C → ℂ} (hx : S.IsMeromorphicTensorAt 0 x P) {m : ℤ} (hm : S.ord 0 x P = m) (h0 : m ≠ 0) :
    ∃ ψ r, 0 < r ∧ S.Param ψ (ball 0 r) ∧ ψ 0 = P ∧ ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → x (ψ z) = z ^ m := by
  set f := S.rd 0 0 x P with hfdef
  set c := S.pt P
  obtain ⟨g, hg, hgc, e⟩ := (meromorphicOrderAt_eq_int_iff hx).1 hm
  obtain ⟨k, hk, hkc, hkg⟩ := basic_exists_root hg hgc h0
  set φ : ℂ → ℂ := fun u => (u - c) * k u with hφ
  have hφa : AnalyticAt ℂ φ c := (analyticAt_id.sub analyticAt_const).mul hk
  have hφc : φ c = 0 := by simp [hφ]
  have hφd : deriv φ c ≠ 0 := by
    have hd : HasDerivAt φ (1 * k c + (c - c) * deriv k c) c :=
      ((hasDerivAt_id c).sub_const c).mul hk.differentiableAt.hasDerivAt
    rw [hd.deriv]; simpa using hkc
  have hfφ : ∀ᶠ u in 𝓝 c, u ≠ c → f u = φ u ^ m := by
    rw [eventually_nhdsWithin_iff] at e
    filter_upwards [e, hkg] with u hu hu' hne
    show S.rd 0 0 x P u = φ u ^ m
    rw [hu hne, smul_eq_mul, ← hu', hφ, mul_zpow]
  obtain ⟨σ, hσ, hσz, hl, hr⟩ := basic_exists_inv hφa hφd
  rw [hφc] at hσ hσz hr
  have hσc : Tendsto σ (𝓝 0) (𝓝 c) := by have := hσ.continuousAt.tendsto; rwa [hσz] at this
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ σ w ∧ σ w ∈ (chartAt ℂ P).target ∧ φ (σ w) = w ∧
      (σ w ≠ c → f (σ w) = φ (σ w) ^ m) := by
    filter_upwards [hσ.eventually_analyticAt, hσc.eventually ((chartAt ℂ P).open_target.mem_nhds (pt_mem P)),
      hr, hσc.eventually hfφ] with w h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hpar : S.Param (S.loc P ∘ σ) (ball 0 r) := by
    refine ⟨isOpen_ball, ?_, ?_, ?_⟩
    · intro u hu v hv e'
      have e2 : σ u = σ v := (param_loc P).inj (hball u hu).2.1 (hball v hv).2.1 e'
      rw [← (hball u hu).2.2.1, ← (hball v hv).2.2.1, e2]
    · intro w hw
      exact (((chartAt ℂ P).continuousAt_symm (hball w hw).2.1).comp (hball w hw).1.continuousAt).continuousWithinAt
    · intro w hw
      show AnalyticAt ℂ ((chartAt ℂ (S.loc P (σ w)) ∘ S.loc P) ∘ σ) w
      exact AnalyticAt.comp_of_eq (analyticAt_chart_transition P _ (hball w hw).2.1 (mem_chart_source ℂ _)) (hball w hw).1 rfl
  refine ⟨S.loc P ∘ σ, r, hr0, hpar, ?_, fun w hw hw0 => ?_⟩
  · simp [hσz, c, loc_pt]
  · have hne : σ w ≠ c := by
      intro h'
      apply hw0
      rw [← (hball w hw).2.2.1, h', hφc]
    have := (hball w hw).2.2.2 hne
    rw [(hball w hw).2.2.1] at this
    simpa [hfdef, chartCoeff_type_zero_zero] using this

end Surf
end AbcNumberFields.Torelli
