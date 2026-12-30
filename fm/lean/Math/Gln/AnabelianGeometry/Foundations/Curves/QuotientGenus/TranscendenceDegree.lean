import Mathlib

namespace PadicSections
namespace G

open Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

theorem isTranscendenceBasis_of_isAlgebraic_adjoin₃ {k F : Type} [Field k] [Field F] [Algebra k F] (x : F)
    (hx : Transcendental k x) (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) F) :
    IsTranscendenceBasis k (fun _ : Unit => x) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_unique_type_iff.mpr hx, ?_⟩
  rw [Set.range_const]
  exact IntermediateField.isAlgebraic_adjoin_iff_top.mp halg

theorem trdeg_eq_one_of_isAlgebraic_adjoin₃ {k F : Type} [Field k] [Field F] [Algebra k F] (x : F)
    (hx : Transcendental k x) (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) F) :
    Algebra.trdeg k F = 1 := by
  rw [← (isTranscendenceBasis_of_isAlgebraic_adjoin₃ x hx halg).cardinalMk_eq_trdeg]
  simp

theorem exists_transcendental_isAlgebraic_subfield {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
    [Algebra E F] [IsScalarTower k E F] [Algebra.IsAlgebraic E F] (x : F)
    (hx : Transcendental k x) (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {x}) F) :
    ∃ z : E, Transcendental k z ∧ Algebra.IsAlgebraic (IntermediateField.adjoin k {z}) E ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k {algebraMap E F z}) F := by
  have hF := trdeg_eq_one_of_isAlgebraic_adjoin₃ x hx halg
  have hadd := trdeg_add_eq k E (A := F)
  rw [trdeg_eq_zero (R := E) (A := F), add_zero, hF] at hadd
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  have hcard : #s = 1 := by rw [hs.cardinalMk_eq_trdeg, hadd]
  obtain ⟨hsub, ⟨z⟩⟩ := Cardinal.eq_one_iff_unique.mp hcard
  have hsz : s = {z.1} := by
    ext w
    constructor
    · intro hw
      have := Subsingleton.elim (⟨w, hw⟩ : s) z
      simp [← this]
    · intro hw
      rw [Set.mem_singleton_iff.mp hw]
      exact z.2
  have hzt : Transcendental k z.1 :=
    (algebraicIndependent_singleton_iff (x := ((↑) : s → E)) z).mp hs.1
  refine ⟨z.1, hzt, ?_, ?_⟩
  · have := hs.isAlgebraic_field
    rwa [Subtype.range_coe, hsz] at this
  · have hzt' : Transcendental k (algebraMap E F z.1) :=
      (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective E F)).mpr hzt
    have hb : IsTranscendenceBasis k (fun _ : Unit => algebraMap E F z.1) := by
      refine AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
        (algebraicIndependent_unique_type_iff.mpr hzt') ?_
      rw [hF]; simp
    have := hb.isAlgebraic_field
    rwa [Set.range_const] at this

end G
end PadicSections
