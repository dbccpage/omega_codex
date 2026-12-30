import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.AlgebraicElements

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem ax_lemma_of_dense_algebraic (K : Subfield CC) (hKc : IsClosed (K : Set CC))
    (hpK0 : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hdense : Dense {s : CC | IsAlgebraic K s}) (x : CC) (e : ℝ)
    (he : ∀ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) → (∀ a ∈ K, σ a = a) → ‖σ x - x‖ ≤ e) :
    ∃ y ∈ K, ‖x - y‖ ≤ (p : ℝ) ^ 2 * e := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have he0 : 0 ≤ e := by simpa using he (RingEquiv.refl CC) (fun _ => rfl) (fun _ _ => rfl)
  have happ : ∀ δ : ℝ, 0 < δ → ∃ y ∈ K, ‖x - y‖ ≤ (p : ℝ) ^ 2 * max δ e := by
    intro δ hδ
    have hxcl : x ∈ closure {s : CC | IsAlgebraic K s} := by
      rw [hdense.closure_eq]; trivial
    obtain ⟨x', hx'alg, hxx'⟩ := Metric.mem_closure_iff.mp hxcl δ hδ
    rw [dist_eq_norm] at hxx'
    have he' : ∀ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) → (∀ a ∈ K, σ a = a) →
        ‖σ x' - x'‖ ≤ max δ e := by
      intro σ hσn hσK
      have e1 : σ x' - x' = σ (x' - x) + ((σ x - x) + (x - x')) := by rw [map_sub]; ring
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [hσn, norm_sub_rev]; exact (le_of_lt hxx').trans (le_max_left _ _)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact (he σ hσn hσK).trans (le_max_right _ _)
        · exact (le_of_lt hxx').trans (le_max_left _ _)
    obtain ⟨y, hyK, hy⟩ := ax_lemma_of_isAlgebraic K hKc hpK0 hdense x' hx'alg (max δ e) he'
    refine ⟨y, hyK, ?_⟩
    have e2 : x - y = (x - x') + (x' - y) := by ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy)
    calc ‖x - x'‖ ≤ max δ e := (le_of_lt hxx').trans (le_max_left _ _)
      _ = 1 * max δ e := (one_mul _).symm
      _ ≤ (p : ℝ) ^ 2 * max δ e :=
          mul_le_mul_of_nonneg_right hp1 (le_trans hδ.le (le_max_left _ _))
  rcases he0.lt_or_eq with hpos | hzero
  · obtain ⟨y, hyK, hy⟩ := happ e hpos
    rw [max_self] at hy
    exact ⟨y, hyK, hy⟩
  · subst hzero
    refine ⟨x, ?_, by simp⟩
    rw [← SetLike.mem_coe, ← hKc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := lt_of_lt_of_le one_pos hp1
    obtain ⟨y, hyK, hy⟩ := happ (ε / (2 * (p : ℝ) ^ 2)) (by positivity)
    refine ⟨y, hyK, ?_⟩
    rw [dist_eq_norm]
    rw [max_eq_left (by positivity)] at hy
    calc ‖x - y‖ ≤ (p : ℝ) ^ 2 * (ε / (2 * (p : ℝ) ^ 2)) := hy
      _ = ε / 2 := by
          have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
          field_simp
      _ < ε := by linarith

theorem isAlgebraic_of_isAlgebraicOverSubfield_of_le (K L : Subfield CC) (hKL : K ≤ L) {s : CC} (hs : isAlgebraicOverSubfield K s) :
    IsAlgebraic L s := by
  obtain ⟨q, hq0, hqc, hqs⟩ := hs
  have hl : q ∈ lifts (algebraMap L CC) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨q.coeff n, hKL (hqc n)⟩, rfl⟩
  obtain ⟨q', hq'⟩ := (mem_lifts _).mp hl
  refine ⟨q', ?_, ?_⟩
  · intro h; apply hq0; rw [← hq', h, Polynomial.map_zero]
  · rw [aeval_def, eval₂_eq_eval_map, hq', hqs]

theorem dense_isAlgebraic_of_gaussField_le (S : gaussFieldSetting p CC) (L : Subfield CC) (hL : S.FF ≤ L) :
    Dense {s : CC | IsAlgebraic L s} := by
  refine (dense_iff_closure_eq.mpr S.dense).mono ?_
  intro s hs
  exact isAlgebraic_of_isAlgebraicOverSubfield_of_le S.FF L hL hs

theorem axLemmaBaseField_holds (S : gaussFieldSetting p CC) : axLemmaBaseField S := by
  intro x e he
  refine ax_lemma_of_dense_algebraic S.FF (isClosed_FF S) S.norm_p (dense_isAlgebraic_of_gaussField_le S S.FF le_rfl) x e ?_
  intro σ hσn hσK
  exact he ⟨σ, hσn, hσK⟩

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
