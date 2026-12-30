import Gln.AnabelianGeometry.Foundations.LieTheory.TraceForm.ConjugationBrackets

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Module LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def endDerivedSeries (D0 : Submodule K (Module.End K V)) : ℕ → Submodule K (Module.End K V)
  | 0 => D0
  | j + 1 => Submodule.span K (bracketSet (endDerivedSeries D0 j : Set (Module.End K V)) (endDerivedSeries D0 j))

theorem endDerivedSeries_succ_le (D0 : Submodule K (Module.End K V))
    (hD0 : ∀ a ∈ D0, ∀ b ∈ D0, ⁅a, b⁆ ∈ D0) : ∀ j, endDerivedSeries D0 (j + 1) ≤ endDerivedSeries D0 j := by
  intro j
  induction j with
  | zero =>
    show Submodule.span K _ ≤ D0
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hD0 a ha b hb
  | succ j ih =>
    show Submodule.span K _ ≤ Submodule.span K _
    apply Submodule.span_mono
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ih ha, b, ih hb, rfl⟩

theorem endDerivedSeries_le (D0 : Submodule K (Module.End K V))
    (hD0 : ∀ a ∈ D0, ∀ b ∈ D0, ⁅a, b⁆ ∈ D0) : ∀ j, endDerivedSeries D0 j ≤ D0 := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (endDerivedSeries_succ_le D0 hD0 j).trans ih

theorem endDerivedSeries_stab [FiniteDimensional K V] (D0 : Submodule K (Module.End K V))
    (hD0 : ∀ a ∈ D0, ∀ b ∈ D0, ⁅a, b⁆ ∈ D0) : ∃ j, endDerivedSeries D0 (j + 1) = endDerivedSeries D0 j := by
  by_contra h
  push Not at h
  have key : ∀ j, Module.finrank K (endDerivedSeries D0 j) + j ≤ Module.finrank K D0 := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hlt : endDerivedSeries D0 (j + 1) < endDerivedSeries D0 j :=
        lt_of_le_of_ne (endDerivedSeries_succ_le D0 hD0 j) (h j)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have := key (Module.finrank K D0 + 1)
  omega

theorem endConj_mem_endDerivedSeries (D0 : Submodule K (Module.End K V)) (g : V ≃ₗ[K] V)
    (h0 : ∀ x ∈ D0, endConj g x ∈ D0) : ∀ j, ∀ x ∈ endDerivedSeries D0 j, endConj g x ∈ endDerivedSeries D0 j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih => exact endConj_mem_span_bracketSet g _ _ ih ih

end Hzk
end G
end PadicSections
