import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireFunctionLimit
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

lemma boundedOnStrips_sub {E F : ℂ → ℂ} (hE : IsEntireBoundedInStrips E) (hF : IsEntireBoundedInStrips F) : IsEntireBoundedInStrips (fun s => E s - F s) := by
  refine ⟨hE.1.sub hF.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := hE.2 a b
  obtain ⟨D, hD⟩ := hF.2 a b
  exact ⟨C + D, fun s h1 h2 => (norm_sub_le _ _).trans (add_le_add (hC s h1 h2) (hD s h1 h2))⟩

theorem main : PhragmenLindelofStrip₂ → St_lim := by
  intro hpl E σ₀ hE hc
  have key : ∀ a b : ℝ, UniformCauchySeqOn E atTop {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
    intro a b
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set T : ℝ := |a| + |b| + |σ₀| + 1 with hT
    have hT0 : 0 < T := by positivity
    have hTs : σ₀ < T := by linarith [le_abs_self σ₀, abs_nonneg a, abs_nonneg b]
    obtain ⟨N1, h1⟩ := hc T (by rwa [abs_of_pos hT0]) (ε / 2) (half_pos hε)
    obtain ⟨N2, h2⟩ := hc (-T) (by rwa [abs_neg, abs_of_pos hT0]) (ε / 2) (half_pos hε)
    refine ⟨max N1 N2, fun m hm n hn s hs => ?_⟩
    have h := hpl (fun s => E m s - E n s) (-T) T (ε / 2) (boundedOnStrips_sub (hE m) (hE n)) (by linarith) ?_ s
      (by linarith [hs.1, neg_abs_le a, abs_nonneg b, abs_nonneg σ₀]) (by linarith [hs.2, le_abs_self b, abs_nonneg a, abs_nonneg σ₀])
    · rw [dist_eq_norm]; linarith
    · intro w hw
      have hw' : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
      rcases hw with hw | hw
      · have := h2 m (le_of_max_le_right hm) n (le_of_max_le_right hn) w.im
        rw [← hw, ← hw'] at this; exact this
      · have := h1 m (le_of_max_le_left hm) n (le_of_max_le_left hn) w.im
        rw [← hw, ← hw'] at this; exact this
  have hp : ∀ s : ℂ, ∃ e, Tendsto (fun n => E n s) atTop (𝓝 e) := by
    intro s
    exact cauchySeq_tendsto_of_complete ((key s.re s.re).cauchySeq ⟨le_rfl, le_rfl⟩)
  choose E' hE' using hp
  have hu : ∀ a b : ℝ, TendstoUniformlyOn E E' atTop {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    fun a b => (key a b).tendstoUniformlyOn_of_tendsto fun s _ => hE' s
  refine ⟨E', ⟨?_, fun a b => ?_⟩, hu⟩
  · have hl : TendstoLocallyUniformlyOn E E' atTop univ := by
      intro v hv x _
      refine ⟨{s : ℂ | x.re - 1 ≤ s.re ∧ s.re ≤ x.re + 1}, ?_, hu _ _ v hv⟩
      rw [nhdsWithin_univ]
      have ho : IsOpen (Complex.re ⁻¹' Ioo (x.re - 1) (x.re + 1)) := isOpen_Ioo.preimage Complex.continuous_re
      refine mem_of_superset (ho.mem_nhds ⟨by simp, by simp⟩) fun s hs => ⟨hs.1.le, hs.2.le⟩
    have := hl.differentiableOn (Eventually.of_forall fun n => (hE n).1.differentiableOn) isOpen_univ
    exact differentiableOn_univ.1 this
  · obtain ⟨N, hN⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hu a b)) 1 one_pos).exists
    obtain ⟨C, hC⟩ := (hE N).2 a b
    refine ⟨C + 1, fun s h1 h2 => ?_⟩
    have h3 := hN s ⟨h1, h2⟩
    rw [dist_eq_norm] at h3
    have h4 : ‖E' s‖ ≤ ‖E' s - E N s‖ + ‖E N s‖ := by
      simpa using norm_add_le (E' s - E N s) (E N s)
    linarith [hC s h1 h2]

end GeneralLinearForms.Proofs₂.EntireFunctionLimit
