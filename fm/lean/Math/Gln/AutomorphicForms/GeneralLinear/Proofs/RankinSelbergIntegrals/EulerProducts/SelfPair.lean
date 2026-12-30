import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelfPairEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem open_re (x : ℝ) : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const Complex.continuous_re

theorem main : TwistsAndConjugates.ConjugateFormExists → AdelicAnalysis.St_char → St_patch → St_I0 → SatakeParameterPowerBound → St_log → St_lp → St_pos1 → St_self := by
  intro hcj hch hpatch hI0 hcr hlog hlp hpos k _ _ S a ⟨f, hf⟩
  obtain ⟨g, hg⟩ := hcj k f
  obtain ⟨S₀, hS₀⟩ := hI0 k
  obtain ⟨u, σ₀, hσ₀, hG⟩ := hS₀ f g S a (cj a) trivial hf (fun v hv => hg v _ (hf v hv))
  have hgood : ∀ R, 1 < R → ∃ B, Good S (fun v Y => eulerFactorPolynomial (ten (a v) (cj a v)) Y) (1 + u * I) σ₀ R B
      (∀ v ∉ S, a v = (cj a v).map fun z => (qs v (u * I))⁻¹ / 1 / z) := fun R hR => by
    obtain ⟨C, hC⟩ := hG 1 R one_pos hR
    have := hC S subset_rfl Finset.inter_subset_left 1 (fun _ => 1)
      ⟨show Continuous fun _ => (1 : ℂ) from continuous_const, by simp, by simp⟩ (by simp) (fun v _ t j _ => by simp)
    exact ⟨_, by simpa only [one_mul] using this⟩
  obtain ⟨H, hH, hprod, -, -⟩ := hpatch k S _ _ σ₀ _ (by simp) hσ₀ hgood
  obtain ⟨c, hc⟩ := hcr f.n
  have hb : ∀ v ∉ S, (a v).card ≤ f.n ∧ ∀ z ∈ a v, ‖z‖ ≤ q v ^ c := fun v hv => ⟨(hf v hv).1.le, hc k f v _ rfl (hf v hv)⟩
  obtain ⟨η, -, -, hη⟩ := (hch k).1 f
  obtain ⟨x₀, hx₀, hns⟩ := hlp k S a f.n f.pos (fun v hv => ⟨(hf v hv).1, (hη v _ (hf v hv)).2⟩)
  have hHa : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ H s := fun s hs => hH.analyticAt ((open_re 0).mem_nhds hs)
  have key : ∀ G : ℂ → ℂ, (∀ x : ℝ, 0 < x → AnalyticAt ℂ G x) → (∀ x : ℝ, σ₀ < x → G x = H x / (x - (1 + u * I))) → False :=
    fun G h1 h2 => hns (hpos k S a f.n c 0 σ₀ G hb h1 (fun x hx => by
      rw [h2 x hx]; exact hprod x (by simpa using hx)) x₀ hx₀)
  have hu : u = 0 := by
    by_contra hu
    refine key (fun s => H s / (s - (1 + u * I))) (fun x hx => (hHa x (by simpa using hx)).div
      (analyticAt_id.sub analyticAt_const) fun h => hu ?_) (fun _ _ => rfl)
    have := congrArg Complex.im h
    simpa using this
  subst hu
  simp only [ofReal_zero, zero_mul, add_zero] at hprod key
  have h1 : H 1 ≠ 0 := by
    intro h1
    refine key (dslope H 1) (fun x hx => ?_) (fun x hx => ?_)
    · exact ((Complex.differentiableOn_dslope ((open_re 0).mem_nhds (by simp))).2 hH).analyticAt
        ((open_re 0).mem_nhds (by simpa using hx))
    · have : (x : ℂ) ≠ 1 := by
        intro h
        have : x = 1 := by exact_mod_cast h
        linarith
      rw [dslope_of_ne _ this, slope_def_field, h1, sub_zero]
  have hne : ∀ s : ℂ, 1 < s.re → s - 1 ≠ 0 := fun s hs h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hsum : ∀ x : ℝ, 1 < x → Summable fun p => ‖ls S (fun v => ten (a v) (cj a v)) x p‖ :=
    hpos k S a f.n c 1 σ₀ (fun s => H s / (s - 1)) hb (fun x hx => (hHa x (by simp; linarith)).div
      (analyticAt_id.sub analyticAt_const) (hne x (by simpa using hx))) (fun x hx => hprod x (by simpa using hx))
  refine ⟨hsum, H, hH, h1, fun s hs => ?_⟩
  have hmid : ∀ s : ℂ, 1 < s.re → 1 < (1 + s.re) / 2 ∧ (1 + s.re) / 2 < s.re := fun s hs => ⟨by linarith, by linarith⟩
  have hL := fun (s : ℂ) (hs : 1 < s.re) => (hlog k S (fun v => ten (a v) (cj a v))).2 _ (hsum _ (hmid s hs).1)
  have hT : DifferentiableOn ℂ (fun s => ∑' p, ls S (fun v => ten (a v) (cj a v)) s p) {s : ℂ | 1 < s.re} := fun s hs =>
    ((hL s hs).2.1.differentiableAt ((open_re _).mem_nhds (hmid s hs).2)).differentiableWithinAt
  have hP : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (a v) (cj a v)) (qs v.1 s))⁻¹)
      (exp (∑' p, ls S (fun v => ten (a v) (cj a v)) s p)) := fun s hs => (hL s hs).2.2 s (hmid s hs).2
  have e := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hT.cexp.analyticOnNhd (open_re 1))
    (((hH.mono fun s (hs : 1 < s.re) => show 0 < s.re by linarith).div (differentiableOn_id.sub_const 1) hne).analyticOnNhd
      (open_re 1)) (convex_halfSpace_re_gt 1).isPreconnected (z₀ := ((σ₀ + 1 : ℝ) : ℂ)) (by simp; linarith) (by
      filter_upwards [(open_re σ₀).mem_nhds (show σ₀ < ((σ₀ + 1 : ℝ) : ℂ).re by simp)] with z hz
      exact (hP z (lt_of_le_of_lt hσ₀ hz)).unique (hprod z hz))
  have := hP s hs
  rwa [show exp (∑' p, ls S (fun v => ten (a v) (cj a v)) s p) = H s / (s - 1) from e hs] at this

end GeneralLinearForms.Proofs₂.SelfPairEulerProduct
