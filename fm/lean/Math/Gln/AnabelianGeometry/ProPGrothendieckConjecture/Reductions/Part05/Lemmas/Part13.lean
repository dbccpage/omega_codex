import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open Matrix
namespace ProPGrothendieck.GrothendieckReductions.S
theorem auxiliaryReduction_holds₂ : NI := by
  intro G k _ r U
  refine ⟨fun h V s => or_iff_not_imp_left.2 fun n => by_contra fun t => ?_, fun h v n => by_contra fun c => ?_⟩
  · obtain ⟨v, m, o⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    obtain ⟨σ, u, e⟩ := h v o
    have l := Submodule.finrank_lt t
    have q := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 m) (by
      rw [finrank_span_singleton o]
      simp at l
      omega)
    obtain ⟨c, w⟩ := Submodule.mem_span_singleton.1 (q.ge (s σ u v m))
    exact e c w.symm
  · push Not at c
    obtain e | e := h (.span k {v}) fun σ u x m => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
      obtain ⟨b, w⟩ := c σ u
      rw [mulVec_smul, w]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    · exact n (Submodule.span_singleton_eq_bot.1 e)
    · have := finrank_span_singleton (K := k) n
      rw [e] at this
      simp at this
end ProPGrothendieck.GrothendieckReductions.S
