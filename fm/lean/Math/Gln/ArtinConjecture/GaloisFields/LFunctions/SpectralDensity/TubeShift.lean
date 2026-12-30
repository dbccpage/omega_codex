import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.SeparateHolomorphy
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open ArtinGaloisProofs.EmptyConfigurationTerm

variable {m : ℕ}

def Tube (σ M η : ℝ) : Set (Fin m → ℂ) := {v | ∃ x ∈ Icc σ M, ∀ a, |(v a).re - x| ≤ η}

theorem re_ln_apply (σ s : Fin m → ℝ) (a : Fin m) : (ln σ s a).re = σ a := by simp [ln]
theorem im_ln_apply (σ s : Fin m → ℝ) (a : Fin m) : (ln σ s a).im = s a := by simp [ln]

theorem continuous_ln' (σ : Fin m → ℝ) : Continuous (ln σ) := by
  unfold ln; exact continuous_pi fun k => by fun_prop

theorem step_box (H : (Fin m → ℂ) → ℂ) (σ M η : ℝ) (x ε : ℝ) (hx : x ∈ Icc σ M) (hε0 : 0 ≤ ε) (hεη : ε ≤ η)
    (hd : ∀ v ∈ Tube (m := m) σ M η, DifferentiableAt ℂ H v) (C : ℝ)
    (hC : ∀ v ∈ Tube (m := m) σ M η, ‖H v‖ ≤ C * wP (fun a => (v a).im)) :
    ∫ t, H (ln (fun _ => x) t) = ∫ t, H (ln (fun _ => x + ε) t) := by
  have hin : ∀ σ' ∈ Icc (fun _ : Fin m => x) (fun _ => x + ε), ∀ s, ln σ' s ∈ Tube (m := m) σ M η := by
    intro σ' hσ' s
    refine ⟨x, hx, fun a => ?_⟩
    rw [re_ln_apply]
    have h1 := hσ'.1 a; have h2 := hσ'.2 a
    simp only at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hbox : Box H (fun _ => x) (fun _ => x + ε) := by
    refine ⟨fun σ' hσ' _ => ?_, fun q hq k _ => ?_, ⟨C, fun σ' hσ' s => ?_⟩⟩
    · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun s => ?_)
      exact (hd _ (hin σ' hσ' s)).continuousAt.comp (continuous_ln' σ').continuousAt
    · refine differentiableAt_update (hd q ⟨x, hx, fun a => ?_⟩) k
      have h1 : x ≤ (q a).re := hq.1 a
      have h2 : (q a).re ≤ x + ε := hq.2 a
      rw [abs_le]; constructor <;> linarith
    · have := hC _ (hin σ' hσ' s)
      simpa [im_ln_apply] using this
  exact hbox.shift (fun _ => by linarith)

theorem shift_tube (H : (Fin m → ℂ) → ℂ) (σ M η : ℝ) (hσM : σ ≤ M) (hη : 0 < η)
    (hd : ∀ v ∈ Tube (m := m) σ M η, DifferentiableAt ℂ H v) (C : ℝ)
    (hC : ∀ v ∈ Tube (m := m) σ M η, ‖H v‖ ≤ C * wP (fun a => (v a).im)) :
    ∫ t, H (ln (fun _ => σ) t) = ∫ t, H (ln (fun _ => M) t) := by
  set N : ℕ := ⌈(M - σ) / η⌉₊ + 1
  have hN : (0 : ℝ) < N := by positivity
  set ε : ℝ := (M - σ) / N
  have hε0 : 0 ≤ ε := div_nonneg (by linarith) hN.le
  have hεη : ε ≤ η := by
    rw [div_le_iff₀ hN]
    have h1 := Nat.le_ceil ((M - σ) / η)
    have h2 : (M - σ) / η ≤ N := by simp only [N]; push_cast; linarith
    rw [div_le_iff₀ hη] at h2
    linarith
  have hstep : ∀ j : ℕ, j ≤ N → ∫ t, H (ln (fun _ => σ) t) = ∫ t, H (ln (fun _ => σ + j * ε) t) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [ih (by omega)]
      have hx : σ + j * ε ∈ Icc σ M := by
        constructor
        · have : 0 ≤ (j : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε0
          linarith
        · have hj' : (j : ℝ) ≤ N := by exact_mod_cast (by omega : j ≤ N)
          have : (j : ℝ) * ε ≤ N * ε := mul_le_mul_of_nonneg_right hj' hε0
          have hNε : (N : ℝ) * ε = M - σ := by simp only [ε]; field_simp
          linarith
      rw [step_box H σ M η (σ + j * ε) ε hx hε0 hεη hd C hC]
      congr 1; funext t; congr 2; funext a; push_cast; ring
  rw [hstep N le_rfl]
  congr 1; funext t; congr 2; funext a
  have hNε : (N : ℝ) * ε = M - σ := by simp only [ε]; field_simp
  linarith

end ArtinGaloisProofs.a12_s4
