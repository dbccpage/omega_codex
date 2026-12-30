import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem algEquiv_mem_adjoin_simple (e : F ≃ₐ[K] F') (x : F) {a : F}
    (ha : a ∈ IntermediateField.adjoin K ({x} : Set F)) :
    e a ∈ IntermediateField.adjoin K ({e x} : Set F') := by
  have h := IntermediateField.adjoin_map (F := K) (S := ({x} : Set F)) e.toAlgHom
  rw [Set.image_singleton] at h
  have h' : IntermediateField.map e.toAlgHom (IntermediateField.adjoin K ({x} : Set F)) =
      IntermediateField.adjoin K ({e x} : Set F') := h
  change e.toAlgHom a ∈ _
  rw [← h']
  exact (IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩

def AdjoinSimpleMapAlgEquiv (e : F ≃ₐ[K] F') (x : F) :
    IntermediateField.adjoin K ({x} : Set F) →+* IntermediateField.adjoin K ({e x} : Set F') where
  toFun a := ⟨e a, algEquiv_mem_adjoin_simple e x a.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem adjoinSimpleMapAlgEquiv_surj (e : F ≃ₐ[K] F') (x : F) :
    Function.Surjective (AdjoinSimpleMapAlgEquiv e x) := by
  intro b
  have hb := algEquiv_mem_adjoin_simple e.symm (e x) b.2
  rw [AlgEquiv.symm_apply_apply] at hb
  exact ⟨⟨e.symm b, hb⟩, by ext; simp [AdjoinSimpleMapAlgEquiv]⟩

theorem algebraMap_comp_adjoinSimpleMapAlgEquiv (e : F ≃ₐ[K] F') (x : F) :
    (algebraMap (IntermediateField.adjoin K ({e x} : Set F')) F').comp (AdjoinSimpleMapAlgEquiv e x) =
      (e.toRingEquiv : F →+* F').comp
        (algebraMap (IntermediateField.adjoin K ({x} : Set F)) F) := by
  ext a; rfl

theorem finrank_adjoin_simple_algEquiv (e : F ≃ₐ[K] F') (x : F) :
    Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F =
      Module.finrank (IntermediateField.adjoin K ({e x} : Set F')) F' :=
  Algebra.finrank_eq_of_equiv_equiv
    (RingEquiv.ofBijective (AdjoinSimpleMapAlgEquiv e x)
      ⟨(AdjoinSimpleMapAlgEquiv e x).injective, adjoinSimpleMapAlgEquiv_surj e x⟩)
    e.toRingEquiv (algebraMap_comp_adjoinSimpleMapAlgEquiv e x)

theorem isFunField_of_algEquiv (e : F ≃ₐ[K] F') (h : IsFunField K F) : IsFunField K F' := by
  obtain ⟨h1, ⟨x, hx, halg⟩, h3⟩ := h
  refine ⟨?_, ⟨e x, ?_, ?_⟩, ?_⟩
  · rw [IntermediateField.fg_def] at h1 ⊢
    obtain ⟨t, ht, htop⟩ := h1
    refine ⟨e.toAlgHom '' t, ht.image _, ?_⟩
    rw [← IntermediateField.adjoin_map, htop]
    exact eq_top_iff.2 fun y _ => (IntermediateField.mem_map _).2 ⟨e.symm y, trivial, by simp⟩
  · exact fun h' => hx ((isAlgebraic_algHom_iff e.toAlgHom e.injective).1 h')
  · exact Algebra.IsAlgebraic.ringHom_of_comp_eq (AdjoinSimpleMapAlgEquiv e x)
      (e.toRingEquiv : F →+* F') (AdjoinSimpleMapAlgEquiv e x).injective e.surjective
      (algebraMap_comp_adjoinSimpleMapAlgEquiv e x)
  · intro a ha
    have ha' : IsAlgebraic K (e.toAlgHom (e.symm a)) := by simpa using ha
    obtain ⟨c, hc⟩ := h3 _ ((isAlgebraic_algHom_iff e.toAlgHom e.injective).1 ha')
    exact ⟨c, by rw [← e.commutes, hc]; simp⟩

end G
end PadicSections
