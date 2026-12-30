import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Descent

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentSchwartzFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

lemma chi_ex {𝕜 : Type} [RCLike 𝕜] (α : 𝕜 → ℂ) (h2 : HasCompactSupport α) (h3 : (0 : 𝕜) ∉ tsupport α) :
    ∃ χ : 𝕜 → 𝕜, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ ∀ z ∈ tsupport α, χ z = z⁻¹ := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport α).isOpen_compl 0 h3
  obtain ⟨R, hR⟩ := h2.isCompact.isBounded.subset_closedBall (0 : 𝕜)
  let f1 : ContDiffBump (0 : 𝕜) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let f2 : ContDiffBump (0 : 𝕜) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun z => ((f1 z * (1 - f2 z) : ℝ) : 𝕜) * z⁻¹, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have : (fun z : 𝕜 => ((f1 z * (1 - f2 z) : ℝ) : 𝕜) * z⁻¹) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [f2.eventuallyEq_one] with z hz
        rw [hz]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
    · refine ContDiffAt.mul ?_ (contDiffAt_inv ℝ hz)
      have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : 𝕜 => f1 z * (1 - f2 z)) := f1.contDiff.mul (contDiff_const.sub f2.contDiff)
      exact (RCLike.ofRealCLM (K := 𝕜)).contDiff.contDiffAt.comp z this.contDiffAt
  · have : HasCompactSupport (fun z : 𝕜 => f1 z) := f1.hasCompactSupport
    refine HasCompactSupport.intro this.isCompact fun z hz => ?_
    have : f1 z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [this]
  · intro z hz
    have e1 : f1 z = 1 := f1.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hz))
    have e2 : f2 z = 0 := by
      apply f2.zero_of_le_dist
      by_contra h
      exact hb (Metric.mem_ball.2 (not_le.1 h)) hz
    simp [e1, e2]

lemma bd_of {E : Type} [NormedAddCommGroup E] (f : E → ℂ) (h : HasCompactSupport f) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall (0 : E)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have := hR (subset_tsupport f hx)
  rw [mem_closedBall_zero_iff] at this
  exact this.trans (le_max_left _ _)

end GeneralLinearForms.Proofs₂.DescentSchwartzFunction
