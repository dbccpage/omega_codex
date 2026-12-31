import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EntireContinuation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseEntireFunctions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem idt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → f s = g s) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hga : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  apply hfa.eq_of_eventuallyEq hga (z₀ := ((σ + 1 : ℝ) : ℂ))
  have : {s : ℂ | σ < s.re} ∈ 𝓝 ((σ + 1 : ℝ) : ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [this] with s hs using h s hs

theorem can (hfo : ConverseTheoremPreliminaries.FiniteOrderInStripsRules) {f g h : ℂ → ℂ} (hh : Differentiable ℂ h) (h0 : h ≠ 0) (hf : Continuous f) (hg : Continuous g)
    (e : ∀ s, f s * h s = g s * h s) (s : ℂ) : f s = g s :=
  hfo.2.2.2.2 f g h (s.re - 1) hh h0 hf.continuousOn hg.continuousOn (fun s _ => e s) s (by linarith)

theorem exists_halfPlane_EL_ne_zero (L : Multiset CharacterEntry) : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → GaussianGammaProductLeft ℝ L s ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, fun s _ => by simp [GaussianGammaProductLeft]⟩
  | cons x L ih =>
    obtain ⟨σ, h⟩ := ih
    refine ⟨max σ (-x.2.re), fun s hs => ?_⟩
    have h1 := h s (lt_of_le_of_lt (le_max_left _ _) hs)
    have h2 : 0 < s.re + x.2.re := by have := lt_of_le_of_lt (le_max_right _ _) hs; linarith
    unfold GaussianGammaProductLeft at h1 ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) ?_) h1
    have hd : dd ℝ = 1 := by simp [dd]
    unfold iL
    rw [if_pos hd]
    refine inv_ne_zero (Gammaℝ_ne_zero_of_re_pos ?_)
    have : (0 : ℝ) ≤ wt ℝ x.1 := Nat.cast_nonneg _
    simp only [add_re, natCast_re]
    linarith

theorem prod_EL_ne_zero {ι : Type} [Fintype ι] (L : ι → Multiset CharacterEntry) : (fun s => ∏ τ, GaussianGammaProductLeft ℝ (L τ) s) ≠ 0 := by
  choose σ h using fun τ => exists_halfPlane_EL_ne_zero (L τ)
  intro e
  have := congrFun e ((∑ τ, |σ τ| + 1 : ℝ) : ℂ)
  refine Finset.prod_ne_zero_iff.2 (fun τ _ => h τ _ ?_) this
  have : |σ τ| ≤ ∑ τ, |σ τ| := Finset.single_le_sum (f := fun τ => |σ τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have := le_abs_self (σ τ)
  simp only [ofReal_re]
  linarith

theorem rg_sum_eq_prod {ι : Type} (t : Finset ι) (μ : ι → Multiset ℂ) (s : ℂ) : rg (∑ τ ∈ t, μ τ) s = ∏ τ ∈ t, rg (μ τ) s := by
  induction t using Finset.induction_on with
  | empty => simp [rg]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]; simp [rg]

theorem finiteOrder_prod (hfo : ConverseTheoremPreliminaries.FiniteOrderInStripsRules) {ι : Type} [Fintype ι] (E : ι → ℂ → ℂ) (h : ∀ τ, IsEntireFiniteOrderInStrips (E τ)) : IsEntireFiniteOrderInStrips fun s => ∏ τ, E τ s := by
  have : IsEntireFiniteOrderInStrips (∏ τ, E τ) := Finset.prod_induction _ IsEntireFiniteOrderInStrips (fun a b => hfo.1 a b) (hfo.2.2.1 1) (fun τ _ => h τ)
  have e : (∏ τ, E τ) = fun s => ∏ τ, E τ s := by ext s; simp
  rwa [e] at this

theorem core (hfo : ConverseTheoremPreliminaries.FiniteOrderInStripsRules) {Λ Λ' a b A B r r' u : ℂ → ℂ} {c : ℂ} (σ : ℝ) (hc : c ≠ 0) (hΛ : Differentiable ℂ Λ) (hΛ' : Differentiable ℂ Λ')
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (hr : Differentiable ℂ r) (hr' : Differentiable ℂ r')
    (hu : Differentiable ℂ fun s => (u s)⁻¹) (a0 : a ≠ 0) (A0 : A ≠ 0) (u0 : ∀ s, u s ≠ 0)
    (G : ∀ s : ℂ, σ < s.re → Λ (1 - s) * (c * b (1 - s)) = a (1 - s) * Λ' s) (fl : ∀ s, A s * b s = a s * B s)
    (ga : ∀ s, B s * r s = u s * A s * r' (1 - s)) :
    (∀ s, Λ s * (c * B s) = A s * Λ' (1 - s)) ∧ ∀ s, Λ s * r' (1 - s) = (c⁻¹ * (u s)⁻¹) * Λ' (1 - s) * r s := by
  have G1 : ∀ s, Λ s * (c * b s) = a s * Λ' (1 - s) := by
    intro s
    have := congrFun (idt (f := fun s => Λ (1 - s) * (c * b (1 - s))) (g := fun s => a (1 - s) * Λ' s) (by fun_prop) (by fun_prop) σ G) (1 - s)
    simpa using this
  have C1 : ∀ s, Λ s * (c * B s) = A s * Λ' (1 - s) := by
    refine can hfo ha a0 (Differentiable.continuous (𝕜 := ℂ) (by fun_prop)) (Differentiable.continuous (𝕜 := ℂ) (by fun_prop)) fun s => ?_
    linear_combination (A s) * G1 s - Λ s * c * fl s
  refine ⟨C1, ?_⟩
  refine can hfo hA A0 (Differentiable.continuous (𝕜 := ℂ) (by fun_prop)) (Differentiable.continuous (𝕜 := ℂ) (by fun_prop)) fun s => ?_
  have h1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have h2 : u s * (u s)⁻¹ = 1 := mul_inv_cancel₀ (u0 s)
  linear_combination (c⁻¹ * (u s)⁻¹ * r s) * C1 s - (Λ s * c * c⁻¹ * (u s)⁻¹) * ga s - (Λ s * A s * r' (1 - s) * u s * (u s)⁻¹) * h1 - (Λ s * A s * r' (1 - s)) * h2

end GeneralLinearForms.Proofs₂.ConverseEntireFunctions
