import Mathlib

namespace ProPGrothendieck.MarkedLine

theorem exists_eq_coe_of_forall_galois_fixed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [IsGalois F Ω] (x : Ω) (h : ∀ s : Ω ≃ₐ[F] Ω, s x = x) : ∃ f : F, x = f := by
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 h
  exact ⟨f, hf.symm⟩

end ProPGrothendieck.MarkedLine
