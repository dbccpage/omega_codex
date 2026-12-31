import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.ConnectedComplement

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf}

theorem smoothAt_ofReal_comp {g : S.C → ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {P : S.C}
    (hg : S.SmoothAt 0 0 (fun Q => (g Q : ℂ)) P) : S.SmoothAt 0 0 (fun Q => (φ (g Q) : ℂ)) P := by
  unfold SmoothAt at *
  rw [chartCoeff_type_zero_zero] at *
  have hF : ContDiff ℝ ∞ (fun w : ℂ => ((φ w.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hφ.comp Complex.reCLM.contDiff)
  filter_upwards [hg] with u hu
  have := hF.contDiffAt.comp u hu
  simpa [Function.comp_def] using this

theorem smoothAt_ofReal_add {g g' : S.C → ℝ} {P : S.C} (hg : S.SmoothAt 0 0 (fun Q => (g Q : ℂ)) P)
    (hg' : S.SmoothAt 0 0 (fun Q => (g' Q : ℂ)) P) : S.SmoothAt 0 0 (fun Q => ((g Q + g' Q : ℝ) : ℂ)) P := by
  have := hg.add hg'
  simpa using this

theorem smoothAt_ofReal_mul {g g' : S.C → ℝ} {P : S.C} (hg : S.SmoothAt 0 0 (fun Q => (g Q : ℂ)) P)
    (hg' : S.SmoothAt 0 0 (fun Q => (g' Q : ℂ)) P) : S.SmoothAt 0 0 (fun Q => ((g Q * g' Q : ℝ) : ℂ)) P := by
  have := hg.fun_mul hg'
  simpa using this

theorem smoothAt_ofReal_inv {g : S.C → ℝ} {P : S.C} (hg : S.SmoothAt 0 0 (fun Q => (g Q : ℂ)) P) (h0 : g P ≠ 0) :
    S.SmoothAt 0 0 (fun Q => ((g Q)⁻¹ : ℝ) : S.C → ℂ) P := by
  have := hg.inv (by exact_mod_cast h0)
  simpa using this

theorem smoothAt_ofReal_sum {ι : Type*} (s : Finset ι) (g : ι → S.C → ℝ) {P : S.C}
    (h : ∀ i ∈ s, S.SmoothAt 0 0 (fun Q => (g i Q : ℂ)) P) :
    S.SmoothAt 0 0 (fun Q => ((∑ i ∈ s, g i Q : ℝ) : ℂ)) P := by
  have := SmoothAt.sum s (fun i Q => (g i Q : ℂ)) h
  simpa using this

theorem basic_local_bump (P : S.C) {N : Set S.C} (hN : N ∈ 𝓝 P) : ∃ β : S.C → ℝ,
    (∀ R, S.SmoothAt 0 0 (fun Q => (β Q : ℂ)) R) ∧ (∀ Q, β Q ∈ Icc (0 : ℝ) 1) ∧ {Q | β Q = 1} ∈ 𝓝 P ∧
      tsupport β ⊆ N := by
  classical
  have h1 : ∀ᶠ u in 𝓝 (S.pt P), S.loc P u ∈ N ∧ u ∈ (chartAt ℂ P).target := by
    filter_upwards [(basic_tendsto_loc P).eventually hN, basic_tgt P] with u h1 h2 using ⟨h1, h2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set R := ε / 4 with hRdef
  have hR : 0 < R := by positivity
  let bb : ContDiffBump (S.pt P) := ⟨R, 2 * R, hR, by linarith⟩
  have hcb : closedBall (S.pt P) (2 * R) ⊆ ball (S.pt P) ε := closedBall_subset_ball (by linarith)
  set Kc := S.loc P '' closedBall (S.pt P) (2 * R)
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ P).continuousOn_symm.mono fun u hu => (hball u (hcb hu)).2)
  have hKcs : Kc ⊆ (chartAt ℂ P).source := by
    rintro _ ⟨u, hu, rfl⟩; exact basic_loc_mem (hball u (hcb hu)).2
  set β : S.C → ℝ := fun Q => if Q ∈ (chartAt ℂ P).source then bb (chartAt ℂ P Q) else 0 with hβ
  have hsupp : ∀ Q, Q ∉ Kc → β Q = 0 := by
    intro Q hQ
    simp only [hβ]
    split_ifs with hs
    · by_contra hne
      apply hQ
      have : chartAt ℂ P Q ∈ Function.support bb := hne
      rw [bb.support_eq] at this
      exact ⟨chartAt ℂ P Q, ball_subset_closedBall this, (chartAt ℂ P).left_inv hs⟩
    · rfl
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro R0
    by_cases hR0 : R0 ∈ (chartAt ℂ P).source
    · have hW : ∀ᶠ u in 𝓝 (S.pt R0), u ∈ (chartAt ℂ R0).target ∧ S.loc R0 u ∈ (chartAt ℂ P).source := by
        filter_upwards [basic_tgt R0, (basic_tendsto_loc R0).eventually
          ((chartAt ℂ P).open_source.mem_nhds hR0)] with u h1 h2 using ⟨h1, h2⟩
      unfold SmoothAt; rw [chartCoeff_type_zero_zero]
      filter_upwards [hW.eventually_nhds] with z hz
      have hz0 := hz.self_of_nhds
      have htr := (analyticAt_chart_transition R0 P hz0.1 hz0.2).contDiffAt.restrict_scalars ℝ (n := ∞)
      have hF : ContDiff ℝ ∞ (fun w : ℂ => ((bb w : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp bb.contDiff
      refine (hF.contDiffAt.comp z htr).congr_of_eventuallyEq ?_
      filter_upwards [hz] with u hu
      simp [hβ, hu.2]
    · have hR0K : R0 ∉ Kc := fun h => hR0 (hKcs h)
      have hV : ∀ᶠ u in 𝓝 (S.pt R0), S.loc R0 u ∈ Kcᶜ :=
        (basic_tendsto_loc R0).eventually (hKcc.isClosed.isOpen_compl.mem_nhds hR0K)
      unfold SmoothAt; rw [chartCoeff_type_zero_zero]
      filter_upwards [hV.eventually_nhds] with z hz
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with u hu
      simp [hsupp _ hu]
  · intro Q
    simp only [hβ]
    split_ifs
    · exact ⟨bb.nonneg, bb.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have : ∀ᶠ Q in 𝓝 P, Q ∈ (chartAt ℂ P).source ∧ chartAt ℂ P Q ∈ ball (S.pt P) R := by
      filter_upwards [(chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P),
        ((chartAt ℂ P).continuousAt (mem_chart_source ℂ P)).eventually (ball_mem_nhds (S.pt P) hR)]
        with Q h1 h2 using ⟨h1, h2⟩
    filter_upwards [this] with Q hQ
    simp only [hβ, hQ.1, ↓reduceIte]
    exact bb.one_of_mem_closedBall (ball_subset_closedBall hQ.2)
  · show closure (Function.support β) ⊆ N
    refine (closure_minimal (s := Function.support β) (fun Q (hQ : β Q ≠ 0) => by_contra fun h => hQ (hsupp Q h))
      hKcc.isClosed).trans ?_
    rintro _ ⟨u, hu, rfl⟩; exact (hball u (hcb hu)).1

end Surf
end AbcNumberFields.Torelli
