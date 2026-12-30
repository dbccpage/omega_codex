import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation

open Complex Filter Topology
noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireContinuationProof
open GeneralLinearForms.StandardEntire

def D (R : ℝ) : Set ℂ := {s | ‖s‖ < R ∧ s.re < 1}

lemma D_eq (R : ℝ) : D R = Metric.ball 0 R ∩ {s : ℂ | s.re < 1} := by
  ext s; simp [D]

lemma D_open (R : ℝ) : IsOpen (D R) := by
  rw [D_eq]; exact Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)

lemma D_conn (R : ℝ) : IsPreconnected (D R) := by
  rw [D_eq]; exact ((convex_ball 0 R).inter (convex_halfSpace_re_lt 1)).isPreconnected

lemma agree (H G₁ G₂ : ℂ → ℂ) (R₁ R₂ : ℝ) (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂)
    (d1 : DifferentiableOn ℂ G₁ (D R₁)) (d2 : DifferentiableOn ℂ G₂ (D R₂))
    (e1 : ∀ s : ℂ, ‖s‖ < R₁ → 0 < s.re → s.re < 1 → G₁ s = H s)
    (e2 : ∀ s : ℂ, ‖s‖ < R₂ → 0 < s.re → s.re < 1 → G₂ s = H s) :
    Set.EqOn G₁ G₂ (D R₁) := by
  have sub : D R₁ ⊆ D R₂ := fun s hs => ⟨hs.1.trans_le h12, hs.2⟩
  have hz : ((1 / 2 : ℝ) : ℂ) ∈ D R₁ ∩ {s : ℂ | 0 < s.re} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · rw [Complex.ofReal_re]; norm_num
    · show 0 < ((1 / 2 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; norm_num
  refine (d1.analyticOnNhd (D_open _)).eqOn_of_preconnected_of_eventuallyEq
    ((d2.mono sub).analyticOnNhd (D_open _)) (D_conn _) hz.1 ?_
  have op : IsOpen (D R₁ ∩ {s : ℂ | 0 < s.re}) := (D_open _).inter (isOpen_lt continuous_const continuous_re)
  filter_upwards [op.mem_nhds hz] with s hs
  rw [e1 s hs.1.1 hs.2 hs.1.2, e2 s (hs.1.1.trans_le h12) hs.2 hs.1.2]

theorem main : EntireOfLocalContinuations := by
  intro H hH hG
  choose G dG eG using hG
  refine ⟨fun s => if 0 < s.re then H s else G (‖s‖ + 1) s, fun s₀ => ?_, fun s hs => if_pos hs⟩
  by_cases h0 : 0 < s₀.re
  · have op : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
    refine ((hH s₀ h0).differentiableAt (op.mem_nhds h0)).congr_of_eventuallyEq ?_
    filter_upwards [op.mem_nhds h0] with s hs
    exact if_pos hs
  · have m0 : s₀ ∈ D (‖s₀‖ + 1) := ⟨by linarith, by linarith⟩
    have m1 : s₀ ∈ D (‖s₀‖ + 2) := ⟨by linarith, by linarith⟩
    refine ((dG (‖s₀‖ + 2) s₀ m1).differentiableAt ((D_open _).mem_nhds m1)).congr_of_eventuallyEq ?_
    filter_upwards [(D_open _).mem_nhds m0] with s hs
    have hs1 : ‖s‖ < ‖s₀‖ + 1 := hs.1
    by_cases hp : 0 < s.re
    · simp only [if_pos hp]
      exact (eG _ s (by linarith) hp hs.2).symm
    · simp only [if_neg hp]
      exact agree H _ _ (‖s‖ + 1) (‖s₀‖ + 2) (by linarith [norm_nonneg s]) (by linarith) (dG _) (dG _) (eG _) (eG _)
        ⟨by linarith, hs.2⟩

end GeneralLinearForms.Proofs₂.EntireContinuationProof
