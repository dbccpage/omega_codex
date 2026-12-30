import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.OneStepLinearAlgebra
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.LinearFunctionals

noncomputable section

namespace PadicSections
namespace G

open Submodule PadicSections.K

variable {k X M Y : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup M] [Module k M]
  [AddCommGroup Y] [Module k Y]

theorem finrank_comap_sup_span_singleton (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) (A : Submodule k X) (e : X)
    (hA : FiniteDimensional k (A.comap dg)) :
    FiniteDimensional k ((A ⊔ span k {e}).comap dg) ∧
      Module.finrank k ((A ⊔ span k {e}).comap dg) ≤ Module.finrank k (A.comap dg) + 1 ∧
      (Module.finrank k ((A ⊔ span k {e}).comap dg) = Module.finrank k (A.comap dg) + 1 →
        AnnihilatorOfSupRange ι dg (A ⊔ span k {e}) = AnnihilatorOfSupRange ι dg A) := by
  by_cases h : ∃ f : Y, dg f ∈ A ⊔ span k {e} ∧ dg f ∉ A
  · obtain ⟨f, hf, hnf⟩ := h
    obtain ⟨hL, hO⟩ := comap_sup_span_of_new_preimage ι dg A e f hf hnf
    have hf0 : f ≠ 0 := fun h0 => hnf (by rw [h0, map_zero]; exact zero_mem _)
    rw [hL]
    refine ⟨inferInstance, ?_, fun _ => hO⟩
    have := finrank_sup_add_finrank_inf_eq (A.comap dg) (span k {f})
    rw [finrank_span_singleton hf0] at this
    omega
  · push Not at h
    have hEq : (A ⊔ span k {e}).comap dg = A.comap dg :=
      le_antisymm (fun f hf => h f hf) (comap_mono le_sup_left)
    rw [hEq]
    exact ⟨hA, by omega, fun h1 => by omega⟩

theorem finrank_comap_sup_span_le (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) : ∀ (n : ℕ) (A : Submodule k X)
    (e : Fin n → X), FiniteDimensional k (A.comap dg) →
    FiniteDimensional k ((A ⊔ span k (Set.range e)).comap dg) ∧
      Module.finrank k ((A ⊔ span k (Set.range e)).comap dg) ≤ Module.finrank k (A.comap dg) + n ∧
      (Module.finrank k ((A ⊔ span k (Set.range e)).comap dg) = Module.finrank k (A.comap dg) + n →
        AnnihilatorOfSupRange ι dg (A ⊔ span k (Set.range e)) = AnnihilatorOfSupRange ι dg A) := by
  intro n
  induction n with
  | zero =>
    intro A e hA
    have h : span k (Set.range e) = ⊥ := by
      rw [Set.range_eq_empty e, span_empty]
    rw [h, sup_bot_eq]
    exact ⟨hA, le_rfl, fun _ => rfl⟩
  | succ n ih =>
    intro A e hA
    obtain ⟨h1, h2, h3⟩ := ih A (e ∘ Fin.castSucc) hA
    obtain ⟨g1, g2, g3⟩ := finrank_comap_sup_span_singleton ι dg (A ⊔ span k (Set.range (e ∘ Fin.castSucc)))
      (e (Fin.last n)) h1
    rw [span_range_eq_span_castSucc_sup_last, ← sup_assoc]
    refine ⟨g1, by omega, fun heq => ?_⟩
    rw [g3 (by omega), h3 (by omega)]

end G
end PadicSections
