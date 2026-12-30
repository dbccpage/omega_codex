import Gln.ForMathlib.CommutativeAlgebra.Generators
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Set

variable {F : Type*} [Field F] {W : ValuationSubring F}
variable {R : Type*} [CommRing R] [Algebra R F] [IsNoetherianRing R] (hR : W.IsOver R)
include hR

theorem ValuationSubring.exists_forall_valuation_le {ι : Type*} [Nonempty ι]
    {M : Submodule R F} (fg : M.FG) {a : ι → F}
    (mem : ∀ i, a i ∈ M) : ∃ i, ∀ j, W.valuation (a j) ≤ W.valuation (a i) := by
  obtain ⟨s, subset, spans⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range a)).1
    (fg.of_le (Submodule.span_le.2 (range_subset_iff.2 mem)))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x, hx, largest⟩ :=
    exists_max_image (insert (a i₀) s) W.valuation (toFinite _) (insert_nonempty ..)
  obtain ⟨i, rfl⟩ := insert_subset (mem_range_self i₀) subset hx
  refine ⟨i, fun j ↦ ?_⟩
  have combination : a j ∈ Submodule.span R s := spans.le (Submodule.subset_span ⟨j, rfl⟩)
  exact W.valuation.le_of_mem_span combination (fun r ↦ W.valuation_le_one ⟨_, hR r⟩)
    fun y hy ↦ largest y (.inr hy)
