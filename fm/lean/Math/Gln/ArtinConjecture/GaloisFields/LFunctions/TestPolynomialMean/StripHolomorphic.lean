import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomialMean.LineShift
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip

def IsSeparatelyHolomorphicOnStrip {m : ℕ} (a b : ℝ) (Ψ : (Fin m → ℂ) → ℂ) : Prop :=
  ContinuousOn Ψ (strip m a b) ∧
    ∀ u ∈ strip m a b, ∀ j, DifferentiableOn ℂ (fun w => Ψ (Function.update u j w)) {w | a < w.re ∧ w.re < b}

theorem update_mem_strip {m : ℕ} {a b : ℝ} {u : Fin m → ℂ} (hu : u ∈ strip m a b) (j : Fin m) {w : ℂ}
    (hw : a < w.re ∧ w.re < b) : Function.update u j w ∈ strip m a b := by
  intro k
  by_cases h : k = j
  · subst h; simp only [Function.update_self]; exact ⟨hw.1.le, hw.2.le⟩
  · simp only [Function.update_of_ne h]; exact hu k

theorem differentiable_update_complex {m : ℕ} (u : Fin m → ℂ) (j : Fin m) : Differentiable ℂ (fun w : ℂ => Function.update u j w) := by
  rw [differentiable_pi]
  intro k
  by_cases h : k = j
  · subst h; simpa using differentiable_id
  · simp [Function.update_of_ne h]

theorem IsSeparatelyHolomorphicOnStrip.mul {m : ℕ} {a b : ℝ} {Ψ Φ : (Fin m → ℂ) → ℂ} (h1 : IsSeparatelyHolomorphicOnStrip a b Ψ) (h2 : IsSeparatelyHolomorphicOnStrip a b Φ) :
    IsSeparatelyHolomorphicOnStrip a b (fun u => Ψ u * Φ u) :=
  ⟨h1.1.mul h2.1, fun u hu j => (h1.2 u hu j).mul (h2.2 u hu j)⟩

theorem IsSeparatelyHolomorphicOnStrip.cexp {m : ℕ} {a b : ℝ} {Ψ : (Fin m → ℂ) → ℂ} (h1 : IsSeparatelyHolomorphicOnStrip a b Ψ) : IsSeparatelyHolomorphicOnStrip a b (fun u => exp (Ψ u)) :=
  ⟨continuous_exp.comp_continuousOn h1.1, fun u hu j => (h1.2 u hu j).cexp⟩

theorem IsSeparatelyHolomorphicOnStrip.inv {m : ℕ} {a b : ℝ} {Ψ : (Fin m → ℂ) → ℂ} (h1 : IsSeparatelyHolomorphicOnStrip a b Ψ) (h0 : ∀ u ∈ strip m a b, Ψ u ≠ 0) :
    IsSeparatelyHolomorphicOnStrip a b (fun u => (Ψ u)⁻¹) :=
  ⟨h1.1.inv₀ h0, fun u hu j => (h1.2 u hu j).inv fun w hw => h0 _ (update_mem_strip hu j hw)⟩

theorem IsSeparatelyHolomorphicOnStrip.of_diff {m : ℕ} {a b : ℝ} {Ψ : (Fin m → ℂ) → ℂ} {V : Set (Fin m → ℂ)} (hV : strip m a b ⊆ V)
    (h : DifferentiableOn ℂ Ψ V) : IsSeparatelyHolomorphicOnStrip a b Ψ :=
  ⟨(h.mono hV).continuousOn, fun u hu j => h.comp (differentiable_update_complex u j).differentiableOn fun w hw => hV (update_mem_strip hu j hw)⟩

theorem IsSeparatelyHolomorphicOnStrip.tsum {m : ℕ} {a b : ℝ} {ι : Type} {f : ι → (Fin m → ℂ) → ℂ} {v : ι → ℝ} (hv : Summable v)
    (hc : ∀ p, Continuous (f p)) (hd : ∀ p u j, Differentiable ℂ (fun w => f p (Function.update u j w)))
    (hb : ∀ p, ∀ u ∈ strip m a b, ‖f p u‖ ≤ v p) : IsSeparatelyHolomorphicOnStrip a b (fun u => ∑' p, f p u) := by
  refine ⟨continuousOn_tsum (fun p => (hc p).continuousOn) hv hb, fun u hu j => ?_⟩
  have hO : IsOpen {w : ℂ | a < w.re ∧ w.re < b} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  exact differentiableOn_tsum_of_summable_norm hv (fun p => (hd p u j).differentiableOn) hO
    fun p w hw => hb p _ (update_mem_strip hu j hw)

end ArtinGaloisProofs.MeanTestStrip
