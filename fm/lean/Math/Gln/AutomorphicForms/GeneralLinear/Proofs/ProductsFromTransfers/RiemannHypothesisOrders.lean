import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent

open Complex RamanujanSelberg Set Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RiemannHypothesisSumsOfForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem riemannHypothesis_ord {Θ : CuspFormTheory} (hrh : Θ.CuspidalRiemannHypothesis k) {S : Finset (Pl k)} {a : Sys k} {f : ℂ → ℂ} (ha : Θ.Cusp S a)
    (hE : IsEuler S (fun v => eulerFactorPolynomial (a v)) f) (hm : MeromorphicOn f {s | 1 / 2 < s.re})
    (hR : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ f z) {w : ℂ} (hw : 1 / 2 < w.re) :
    meromorphicOrderAt f w ≤ 0 := by
  by_contra h
  push Not at h
  have hfw : MeromorphicAt f w := hm w hw
  have hgan : AnalyticAt ℂ (toMeromorphicNFAt f w) w :=
    (hfw.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt).1 h.le
  have hgw : toMeromorphicNFAt f w w = 0 := toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero (ne_of_gt h)
  have hoff : ∀ z, z ≠ w → toMeromorphicNFAt f w z = f z :=
    fun z hz => (hfw.eqOn_compl_singleton_toMeromorphicNFAt hz).symm
  have hgNF : MeromorphicAt (toMeromorphicNFAt f w) w := meromorphicNFAt_toMeromorphicNFAt.meromorphicAt
  generalize toMeromorphicNFAt f w = g at hgan hgw hoff hgNF
  have hEg : IsEuler S (fun v => eulerFactorPolynomial (a v)) g := by
    intro z hz
    by_cases hzw : z = w
    · rw [hzw] at hz ⊢
      have hfz : f w = 0 := by
        have h0 := (hR w hz).meromorphicOrderAt_eq
        by_contra hne
        rw [(hR w hz).analyticOrderAt_eq_zero.2 hne] at h0
        rw [h0] at h
        simp at h
      rw [hgw, ← hfz]; exact hE w hz
    · rw [hoff z hzw]; exact hE z hz
  have hmg : MeromorphicOn g {s | 1 / 2 < s.re} := by
    intro z hz
    by_cases hzw : z = w
    · rw [hzw]; exact hgNF
    · refine (hm z hz).congr ?_
      have h1 : ∀ᶠ y in 𝓝 z, y ≠ w := isOpen_ne.mem_nhds hzw
      filter_upwards [nhdsWithin_le_nhds h1] with y hy
      exact (hoff y hy).symm
  exact hrh S a g ha hEg hmg w hw hgan hgw

theorem meromorphicOn_and_analyticAt_div_pole_pow {H : ℂ → ℂ} {u : ℝ} {m : ℕ} (hH : DifferentiableOn ℂ H {s | 0 < s.re}) :
    MeromorphicOn (fun s => H s / (s - 1 - u * I) ^ m) {s | 1 / 2 < s.re} ∧
    ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ (fun s => H s / (s - 1 - u * I) ^ m) z := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have han : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ H z := fun z hz => hH.analyticAt (hopen.mem_nhds hz)
  have polarization_condition : ∀ z : ℂ, AnalyticAt ℂ (fun s : ℂ => (s - 1 - u * I) ^ m) z := fun z => by fun_prop
  constructor
  · intro z hz
    have hz' : 1 / 2 < z.re := hz
    exact (han z (by linarith)).meromorphicAt.div (polarization_condition z).meromorphicAt
  · intro z hz
    refine (han z (by linarith)).div (polarization_condition z) ?_
    apply pow_ne_zero
    intro h0
    have h1 := congrArg Complex.re h0
    simp at h1; linarith

theorem mprod_mero {ι : Type*} (M : Multiset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (h : ∀ i ∈ M, MeromorphicAt (f i) z ∧ meromorphicOrderAt (f i) z ≤ 0) :
    MeromorphicAt (fun w => (M.map fun i => f i w).prod) z ∧
      meromorphicOrderAt (fun w => (M.map fun i => f i w).prod) z ≤ 0 := by
  induction M using Multiset.induction_on with
  | empty =>
    have ha : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
    simp only [Multiset.map_zero, Multiset.prod_zero]
    refine ⟨ha.meromorphicAt, ?_⟩
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 one_ne_zero]
    simp
  | cons a M ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    obtain ⟨h3, h4⟩ := h a (Multiset.mem_cons_self a M)
    have e : (fun w => ((a ::ₘ M).map fun i => f i w).prod) = fun w => f a w * (M.map fun i => f i w).prod := by
      funext w; simp
    rw [e]
    refine ⟨h3.fun_mul h1, ?_⟩
    rw [fun_meromorphicOrderAt_mul h3 h1]
    exact add_nonpos h4 h2

end GeneralLinearForms.Proofs₂.RiemannHypothesisSumsOfForms
