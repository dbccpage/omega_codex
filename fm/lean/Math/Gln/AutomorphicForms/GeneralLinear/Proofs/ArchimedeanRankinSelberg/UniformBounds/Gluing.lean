import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformBoundGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

def SymmetricVerticalStrip (b : ℝ) : Set ℂ := {s | -b < s.re ∧ s.re < b}

theorem isOpen_Sb (b : ℝ) : IsOpen (SymmetricVerticalStrip b) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem isPreconnected_Sb (b : ℝ) : IsPreconnected (SymmetricVerticalStrip b) :=
  ((convex_halfSpace_re_gt (-b)).inter (convex_halfSpace_re_lt b)).isPreconnected

theorem glue (σ : ℝ) (Z A D : ℂ → ℂ)
    (H : ∀ b : ℝ, σ < b → ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s | -b < s.re ∧ s.re < b} ∧
      (∀ δ > 0, ∃ C c : ℝ, ∀ s : ℂ, -b + δ ≤ s.re → s.re ≤ b - δ → ‖E s‖ ≤ C * Real.exp (c * |s.im|)) ∧
      ∀ s : ℂ, σ < s.re → s.re < b → Z s = E s ∧ A s = E (-s) * D s) :
    ∃ (E : ℂ → ℂ) (σ' : ℝ), IsEntireFiniteOrderInStrips E ∧ ∀ s : ℂ, σ' < s.re → Z s = E s ∧ A s = E (-s) * D s := by
  classical
  set τ : ℝ := max σ 0 with hτ
  have hτσ : σ ≤ τ := le_max_left _ _
  have hτ0 : 0 ≤ τ := le_max_right _ _
  let G : ℝ → ℂ → ℂ := fun b => if h : σ < b then Classical.choose (H b h) else 0
  have hG : ∀ b, σ < b → DifferentiableOn ℂ (G b) (SymmetricVerticalStrip b) ∧
      (∀ δ > 0, ∃ C c : ℝ, ∀ s : ℂ, -b + δ ≤ s.re → s.re ≤ b - δ → ‖G b s‖ ≤ C * Real.exp (c * |s.im|)) ∧
      ∀ s : ℂ, σ < s.re → s.re < b → Z s = G b s ∧ A s = G b (-s) * D s := by
    intro b hb
    have := Classical.choose_spec (H b hb)
    simp only [G, dif_pos hb]
    exact this
  have agree : ∀ b b', τ < b → b ≤ b' → ∀ s ∈ SymmetricVerticalStrip b, G b s = G b' s := by
    intro b b' hb hbb' s hs
    have hb1 : σ < b := lt_of_le_of_lt hτσ hb
    have hb2 : σ < b' := lt_of_lt_of_le hb1 hbb'
    have a1 : AnalyticOnNhd ℂ (G b) (SymmetricVerticalStrip b) := (hG b hb1).1.analyticOnNhd (isOpen_Sb b)
    have hsub : SymmetricVerticalStrip b ⊆ SymmetricVerticalStrip b' := fun z hz => ⟨by have := hz.1; linarith, by have := hz.2; linarith⟩
    have a2 : AnalyticOnNhd ℂ (G b') (SymmetricVerticalStrip b) := (((hG b' hb2).1.mono hsub)).analyticOnNhd (isOpen_Sb b)
    set x₀ : ℝ := (τ + b) / 2 with hx
    have hx1 : τ < x₀ := by rw [hx]; linarith
    have hx2 : x₀ < b := by rw [hx]; linarith
    have hz0 : (x₀ : ℂ) ∈ SymmetricVerticalStrip b := ⟨by simp; linarith, by simpa using hx2⟩
    have hev : G b =ᶠ[𝓝 (x₀ : ℂ)] G b' := by
      have ho : IsOpen {s : ℂ | σ < s.re ∧ s.re < b} := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
      have hm : (x₀ : ℂ) ∈ {s : ℂ | σ < s.re ∧ s.re < b} := ⟨by simp; linarith, by simpa using hx2⟩
      filter_upwards [ho.mem_nhds hm] with z hz
      rw [← ((hG b hb1).2.2 z hz.1 hz.2).1, ← ((hG b' hb2).2.2 z hz.1 (lt_of_lt_of_le hz.2 hbb')).1]
    exact a1.eqOn_of_preconnected_of_eventuallyEq a2 (isPreconnected_Sb b) hz0 hev hs
  let B : ℂ → ℝ := fun s => |s.re| + τ + 1
  have hBτ : ∀ s, τ < B s := fun s => by simp only [B]; linarith [abs_nonneg s.re]
  have hBm : ∀ s, s ∈ SymmetricVerticalStrip (B s) := fun s => by
    constructor
    · simp only [B]; linarith [neg_abs_le s.re]
    · simp only [B]; linarith [le_abs_self s.re]
  let E : ℂ → ℂ := fun s => G (B s) s
  have hEb : ∀ b s, B s ≤ b → E s = G b s := fun b s h => agree (B s) b (hBτ s) h s (hBm s)
  refine ⟨E, τ, ⟨?_, ?_⟩, ?_⟩
  · intro s₀
    set b₀ : ℝ := B s₀ + 1 with hb0
    have hb0σ : σ < b₀ := by have := hBτ s₀; linarith
    have hs0 : s₀ ∈ SymmetricVerticalStrip b₀ := ⟨by have := (hBm s₀).1; linarith, by have := (hBm s₀).2; linarith⟩
    have hd : DifferentiableAt ℂ (G b₀) s₀ := (hG b₀ hb0σ).1.differentiableAt ((isOpen_Sb b₀).mem_nhds hs0)
    have hev : E =ᶠ[𝓝 s₀] G b₀ := by
      have ho : IsOpen {s : ℂ | |s.re| < |s₀.re| + 1} := isOpen_lt (continuous_abs.comp continuous_re) continuous_const
      have hm : s₀ ∈ {s : ℂ | |s.re| < |s₀.re| + 1} := by simp
      filter_upwards [ho.mem_nhds hm] with z hz
      apply hEb
      have hz' : |z.re| < |s₀.re| + 1 := hz
      simp only [hb0, B]; linarith
    exact hev.differentiableAt_iff.mpr hd
  · intro a
    set b : ℝ := |a| + τ + 2 with hb
    have hbσ : σ < b := by rw [hb]; linarith [abs_nonneg a]
    obtain ⟨C, c, hC⟩ := (hG b hbσ).2.1 1 one_pos
    refine ⟨|C| * Real.exp (c ^ 2), 2, fun s hs => ?_⟩
    have hsa : |s.re| ≤ |a| := le_trans hs (le_abs_self a)
    have h1 : E s = G b s := hEb b s (by simp only [B, hb]; linarith)
    have h2 := hC s (by rw [hb]; linarith [neg_abs_le s.re]) (by rw [hb]; linarith [le_abs_self s.re])
    rw [h1]
    refine le_trans h2 ?_
    have h3 : |s.im| ≤ 1 + ‖s‖ := by linarith [abs_im_le_norm s]
    have h4 : c * |s.im| ≤ c ^ 2 + (1 + ‖s‖) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith [sq_nonneg (|c| - (1 + ‖s‖)), le_abs_self c, abs_nonneg s.im, abs_nonneg c, norm_nonneg s, sq_abs c,
        mul_le_mul_of_nonneg_left h3 (abs_nonneg c), mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg s.im)]
    calc C * Real.exp (c * |s.im|) ≤ |C| * Real.exp (c * |s.im|) := by gcongr; exact le_abs_self C
      _ ≤ |C| * Real.exp (c ^ 2 + (1 + ‖s‖) ^ (2 : ℝ)) := by gcongr
      _ = |C| * Real.exp (c ^ 2) * Real.exp ((1 + ‖s‖) ^ (2 : ℝ)) := by rw [Real.exp_add]; ring
  · intro s hs
    have hσs : σ < s.re := lt_of_le_of_lt hτσ hs
    have hbσ : σ < B s := lt_of_le_of_lt hτσ (hBτ s)
    have := (hG (B s) hbσ).2.2 s hσs (hBm s).2
    have hB : B (-s) = B s := by simp [B]
    refine ⟨this.1, ?_⟩
    have : E (-s) = G (B s) (-s) := by simp only [E, hB]
    rw [this]; exact (‹Z s = G (B s) s ∧ A s = G (B s) (-s) * D s›).2

theorem main : St_ub1 → RealBlockRankinSelbergContinuation := by
  intro h μ hμ r ν hν L hL f₀ hf₀ X hX hU p hp1 hp2 _ f hf
  obtain ⟨σ, H⟩ := h μ hμ r ν hν L hL f₀ hf₀ X hX p hp1 hp2 f hf (hU f hf).1 (hU f hf).2
  obtain ⟨E, σ', hE, hq⟩ := glue σ (fun s => ze μ ν r.le_succ (Wf μ 1 (bL L) f₀) (Wf μ (-1) X f) s * rg (lR (tR L p)) s)
    (fun s => zd μ ν (Wf μ 1 (bL L) f₀) (Wf μ (-1) X f) (-s) * characterSignPow ℝ (r + 1) X * GaussianGammaProductRight ℝ (entrySums (bL L) X) (-s) * rg (lR (tR L p)) (-s))
    (fun s => GaussianGammaProductLeft ℝ (entrySums (bL L) X) (-s)) H
  exact ⟨E, σ', hE, hq⟩

end GeneralLinearForms.Proofs₂.UniformBoundGluing
