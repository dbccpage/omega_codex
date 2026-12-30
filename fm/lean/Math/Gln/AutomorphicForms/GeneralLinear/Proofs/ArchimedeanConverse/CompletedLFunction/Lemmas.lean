import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EntireContinuation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.EntireFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem idt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → f s = g s) : f = g := by
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((σ + 1 : ℝ) : ℂ)) (hf.differentiableOn.analyticOnNhd isOpen_univ) (hg.differentiableOn.analyticOnNhd isOpen_univ) ?_
  have ho : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds (show σ < (((σ + 1 : ℝ) : ℂ)).re by simp)] with s hs using h s hs

theorem glue {ι : Type} (E D : ι → ℂ → ℂ) (hE : ∀ i, Differentiable ℂ (E i)) (hD : ∀ i, Differentiable ℂ (D i))
    (hx : ∀ i j s, E i s * D j s = E j s * D i s) (hn : ∀ s, ∃ i, D i s ≠ 0) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ∀ i s, Λ s * D i s = E i s := by
  choose i hi using hn
  have key : ∀ j s, E (i s) s / D (i s) s * D j s = E j s := fun j s => by
    rw [div_mul_eq_mul_div, hx, mul_div_assoc, div_self (hi s), mul_one]
  refine ⟨fun s => E (i s) s / D (i s) s, fun s₀ => ?_, key⟩
  have h1 : DifferentiableAt ℂ (fun s => E (i s₀) s / D (i s₀) s) s₀ := (hE _ s₀).div (hD _ s₀) (hi s₀)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(hD (i s₀)).continuous.continuousAt.eventually_ne (hi s₀)] with s hs
  rw [eq_div_iff hs, key]

theorem fo_of_bs₂ {E : ℂ → ℂ} (h : IsEntireBoundedInStrips E) : IsEntireFiniteOrderInStrips E := by
  refine ⟨h.1, fun A => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (-A) A
  refine ⟨|C|, 0, fun s hs => ?_⟩
  have := hC s (abs_le.1 hs).1 (abs_le.1 hs).2
  calc ‖E s‖ ≤ |C| * 1 := by rw [mul_one]; exact this.trans (le_abs_self C)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (abs_nonneg C)

theorem bs_comp_one_sub {E : ℂ → ℂ} (h : IsEntireBoundedInStrips E) : IsEntireBoundedInStrips fun s => E (1 - s) := by
  refine ⟨h.1.comp ((differentiable_const _).sub differentiable_id), fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (1 - b) (1 - a)
  exact ⟨C, fun s h1 h2 => hC _ (by simp; linarith) (by simp; linarith)⟩

theorem core (hfo : FiniteOrderInStripsRules) (hfoq : FiniteOrderInStripsOfMulExpType) {ι : Type} (E D : ι → ℂ → ℂ) (Z : ℂ → ℂ) (hE : ∀ i, IsEntireBoundedInStrips (E i)) (hD : ∀ i, Differentiable ℂ (D i))
    (hX : ∀ i, ∃ C : ℝ, ∀ s, ‖D i s‖ ≤ C * Real.exp (C * ‖s‖)) (hn : ∀ s, ∃ i, D i s ≠ 0)
    (hZ : ∀ i, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → E i s = Z s * D i s) (hc : ∃ σ : ℝ, ContinuousOn Z {s | σ < s.re}) :
    ∃ Λ : ℂ → ℂ, IsEntireFiniteOrderInStrips Λ ∧ (∀ i s, Λ s * D i s = E i s) ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ s = Z s := by
  have hx : ∀ i j s, E i s * D j s = E j s * D i s := fun i j => by
    obtain ⟨σ, h⟩ := hZ i
    obtain ⟨σ', h'⟩ := hZ j
    refine congrFun (idt (f := fun s => E i s * D j s) (g := fun s => E j s * D i s) ((hE i).1.mul (hD j)) ((hE j).1.mul (hD i)) (max σ σ') fun s hs => ?_)
    show E i s * D j s = E j s * D i s
    rw [h s ((le_max_left _ _).trans_lt hs), h' s ((le_max_right _ _).trans_lt hs)]; ring
  obtain ⟨Λ, hΛ, hm⟩ := glue E D (fun i => (hE i).1) hD hx hn
  obtain ⟨i, hi⟩ := hn 0
  have fo : IsEntireFiniteOrderInStrips Λ := hfoq (D i) Λ (hD i) hΛ ⟨0, hi⟩ (hX i) (by
    have : (fun s => Λ s * D i s) = E i := funext (hm i)
    rw [this]; exact fo_of_bs₂ (hE i))
  refine ⟨Λ, fo, hm, ?_⟩
  obtain ⟨σ, h⟩ := hZ i
  obtain ⟨σ', h'⟩ := hc
  refine ⟨max σ σ', hfo.2.2.2.2 Λ Z (D i) (max σ σ') (hD i) (fun e => hi (by rw [e]; rfl)) hΛ.continuous.continuousOn
    (h'.mono fun s hs => (le_max_right σ σ').trans_lt hs) fun s hs => ?_⟩
  rw [hm, h s ((le_max_left _ _).trans_lt hs)]

theorem exp_prod {ι : Type} [Fintype ι] (f : ι → ℂ → ℂ) (h : ∀ i, ∃ C : ℝ, ∀ s, ‖f i s‖ ≤ C * Real.exp (C * ‖s‖)) :
    ∃ C : ℝ, ∀ s, ‖∏ i, f i s‖ ≤ C * Real.exp (C * ‖s‖) := by
  choose C hC using h
  have C0 : ∀ i, 0 ≤ C i := fun i => by
    have := (norm_nonneg _).trans (hC i 0)
    simpa using this
  refine ⟨max (∏ i, C i) (∑ i, C i), fun s => ?_⟩
  rw [norm_prod]
  calc ∏ i, ‖f i s‖ ≤ ∏ i, (C i * Real.exp (C i * ‖s‖)) := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hC i s
    _ = (∏ i, C i) * Real.exp ((∑ i, C i) * ‖s‖) := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul]
    _ ≤ _ := by
      refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (Real.exp_pos _).le ?_
      exact (Finset.prod_nonneg fun i _ => C0 i).trans (le_max_left _ _)

theorem low {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  have : ∀ S : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ≤ f i := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s _ ih =>
      obtain ⟨ε, h0, h⟩ := ih
      refine ⟨min ε (f a), lt_min h0 (hf a), fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨ε, h0, h⟩ := this Finset.univ
  exact ⟨ε, h0, fun i => h i (Finset.mem_univ i)⟩

end GeneralLinearForms.Proofs₂.ConverseCompletedLFunction
