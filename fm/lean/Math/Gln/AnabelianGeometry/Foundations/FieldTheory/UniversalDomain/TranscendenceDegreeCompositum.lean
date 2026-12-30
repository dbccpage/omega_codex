import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

namespace PadicSections.G.TranscendenceDegreeSupBound

open IntermediateField Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem trdeg_adjoin_le (S : Set Ω) : Algebra.trdeg K (adjoin K S) ≤ #S := by
  have e : (MvPolynomial.aeval (Subtype.val : S → Ω)).range = Algebra.adjoin K S := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe]
  have h1 : Algebra.trdeg K (Algebra.adjoin K S) ≤ #S := by
    have := trdeg_le_of_surjective
      ((Subalgebra.equivOfEq _ _ e).toAlgHom.comp (MvPolynomial.aeval (Subtype.val : S → Ω)).rangeRestrict)
      ((Subalgebra.equivOfEq _ _ e).surjective.comp (AlgHom.rangeRestrict_surjective _))
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at this
    exact this
  have : FaithfulSMul K (Algebra.adjoin K S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap K _).injective
  have h0 : Algebra.trdeg (Algebra.adjoin K S) (adjoin K S) = 0 := trdeg_eq_zero_iff.2 inferInstance
  rw [← trdeg_add_eq K (Algebra.adjoin K S) (A := adjoin K S), h0, add_zero]
  exact h1

theorem trdeg_cl_eq (F : IntermediateField K Ω) :
    Algebra.trdeg K ((algebraicClosure F Ω).restrictScalars K) = Algebra.trdeg K F := by
  let e : ((algebraicClosure F Ω).restrictScalars K) ≃ₐ[K] (algebraicClosure F Ω) :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have : FaithfulSMul F (algebraicClosure F Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap F (algebraicClosure F Ω)).injective
  have h0 : Algebra.trdeg F (algebraicClosure F Ω) = 0 := trdeg_eq_zero_iff.2 inferInstance
  rw [e.trdeg_eq, ← trdeg_add_eq K F, h0, add_zero]

theorem trdeg_mono {E E' : IntermediateField K Ω} (h : E ≤ E') :
    Algebra.trdeg K E ≤ Algebra.trdeg K E' :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)

theorem basis_set (E : IntermediateField K Ω) :
    ∃ s : Set Ω, #s ≤ Algebra.trdeg K E ∧ s ⊆ E ∧ ∀ y ∈ E, IsAlgebraic (adjoin K s) y := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K E
  refine ⟨Set.range (fun i : t => ((i : E) : Ω)), ?_, ?_, PadicSections.G.TranscendenceDegreeOfClosure.alg_of_basis E _ ht⟩
  · exact (Cardinal.mk_range_le).trans ht.cardinalMk_eq_trdeg.le
  · rintro _ ⟨i, rfl⟩
    exact (i : E).2

theorem trdeg_sup_le (E F : IntermediateField K Ω) :
    Algebra.trdeg K ↥(E ⊔ F) ≤ Algebra.trdeg K E + Algebra.trdeg K F := by
  obtain ⟨s, hs, -, has⟩ := basis_set E
  obtain ⟨s', hs', -, has'⟩ := basis_set F
  let G := adjoin K (s ∪ s')
  let Y := (algebraicClosure G Ω).restrictScalars K
  have hle : E ⊔ F ≤ Y := by
    refine sup_le ?_ ?_
    · intro y hy
      rw [mem_restrictScalars, mem_algebraicClosure_iff]
      exact PadicSections.G.TranscendenceDegreeOfClosure.alg_mono (adjoin.mono K _ _ Set.subset_union_left) (has y hy)
    · intro y hy
      rw [mem_restrictScalars, mem_algebraicClosure_iff]
      exact PadicSections.G.TranscendenceDegreeOfClosure.alg_mono (adjoin.mono K _ _ Set.subset_union_right) (has' y hy)
  calc Algebra.trdeg K ↥(E ⊔ F) ≤ Algebra.trdeg K Y := trdeg_mono hle
    _ = Algebra.trdeg K G := trdeg_cl_eq G
    _ ≤ #↥(s ∪ s') := trdeg_adjoin_le _
    _ ≤ #s + #s' := Cardinal.mk_union_le s s'
    _ ≤ _ := add_le_add hs hs'

end PadicSections.G.TranscendenceDegreeSupBound
