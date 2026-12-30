import Mathlib
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
namespace ArtinSoluble.X.A12.Norm
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem inner_toLp {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : ⟪hg.toLp, hf.toLp⟫_ℂ = ∫ x, f x * conj (g x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]; rfl

theorem memLp_of_mul_conj {f : X → ℂ} (m : AEStronglyMeasurable f μ) (h : Integrable (fun x => f x * conj (f x)) μ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm m).2 (by simpa [sq] using h.norm)

variable (μ) in
structure GramLim (u : ℕ → X → ℂ) (f : X → ℂ) : Prop where
  mem : ∀ j, MemLp (u j) 2 μ
  pt : ∀ x, Tendsto (u · x) atTop (𝓝 (f x))
  gram : ∃ c, Tendsto (fun p : ℕ × ℕ => ∫ x, u p.1 x * conj (u p.2 x) ∂μ) (atTop ×ˢ atTop) (𝓝 c)

variable {u v : ℕ → X → ℂ} {f g : X → ℂ}

theorem GramLim.tendsto (h : GramLim μ u f) : ∃ m : MemLp f 2 μ, Tendsto (fun j => (h.mem j).toLp) atTop (𝓝 m.toLp) := by
  obtain ⟨c, hc⟩ := h.gram
  have : CauchySeq fun j => (h.mem j).toLp := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have a : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
    have b : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
    have t := ((Complex.continuous_re.tendsto _).comp ((((hc.comp (a.prodMk a)).sub (hc.comp (b.prodMk a))).sub hc).add (hc.comp (b.prodMk b)))).sqrt
    rw [sub_add_cancel, sub_self, Complex.zero_re, Real.sqrt_zero] at t
    refine t.congr fun p => ?_
    rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_sub_self]
    simp only [inner_toLp]; rfl
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete this
  obtain ⟨s, mono, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have eq : F =ᵐ[μ] f := by
    filter_upwards [hs, ae_all_iff.2 fun j => (h.mem j).coeFn_toLp] with x a b
    simp only [b] at a
    exact tendsto_nhds_unique a ((h.pt x).comp mono.tendsto_atTop)
  have m := (Lp.memLp F).ae_eq eq
  exact ⟨m, (Lp.ext (eq.trans m.coeFn_toLp.symm) : F = m.toLp) ▸ hF⟩

theorem GramLim.memLp (h : GramLim μ u f) : MemLp f 2 μ := h.tendsto.1

theorem GramLim.integral_eq (h : GramLim μ u f) (h' : GramLim μ v g) {c : ℂ}
    (t : Tendsto (fun p : ℕ × ℕ => ∫ x, u p.1 x * conj (v p.2 x) ∂μ) (atTop ×ˢ atTop) (𝓝 c)) : ∫ x, f x * conj (g x) ∂μ = c := by
  have := h'.tendsto.2.inner (𝕜 := ℂ) h.tendsto.2
  simp only [inner_toLp] at this
  exact tendsto_nhds_unique this (t.comp (tendsto_id.prodMk tendsto_id))

end ArtinSoluble.X.A12.Norm
