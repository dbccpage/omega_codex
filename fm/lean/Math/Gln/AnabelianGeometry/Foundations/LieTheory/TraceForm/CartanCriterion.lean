import Gln.AnabelianGeometry.Foundations.LieTheory.TraceForm.ConjugationBrackets

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

theorem cartan_criterion_isNilpotent_of_mem_span_bracket (R : LieSubalgebra K (Module.End K M))
    (hR : ∀ x ∈ R, ∀ y ∈ R, trace K M (x * y) = 0) :
    ∀ z ∈ Submodule.span K (bracketSet (R : Set (Module.End K M)) R), IsNilpotent z := by
  have h0 : LieModule.traceForm K R M = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [LieModule.traceForm_apply_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    convert hR x hx y hy using 2
    ext m; rfl
  have hnil := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero h0
  rw [LieModule.isNilpotent_iff_forall' (R := K)] at hnil
  intro z hz
  obtain ⟨w, hw⟩ : ∃ w : LieAlgebra.derivedSeries K R 1, ((w : R) : Module.End K M) = z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      refine ⟨⟨⁅(⟨a, ha⟩ : R), ⟨b, hb⟩⁆, ?_⟩, rfl⟩
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    | zero => exact ⟨0, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, rfl⟩
    | smul c x _ hx => obtain ⟨u, rfl⟩ := hx; exact ⟨c • u, rfl⟩
  have h1 := hnil w
  have he : LieModule.toEnd K (LieAlgebra.derivedSeries K R 1) M w = z := by
    ext m; rw [← hw]; rfl
  rwa [he] at h1

end Hzk
end G
end PadicSections
