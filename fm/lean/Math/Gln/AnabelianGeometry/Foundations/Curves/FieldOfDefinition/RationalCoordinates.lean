import Mathlib

namespace PadicSections
namespace G
namespace BaseFieldCoordinates

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem coordK (F₀ : Subfield F)
    (hlin : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ F₀) → LinearIndependent K x →
      LinearIndependent Ω x)
    {s : Set F} (hs : s ⊆ F₀) (hb : LinearIndependent Ω ((↑) : s → F)) {y : F} (hyF : y ∈ F₀)
    (hy : y ∈ Submodule.span Ω (Set.range ((↑) : s → F))) (i : s) :
    hb.repr ⟨y, hy⟩ i ∈ Set.range (algebraMap K Ω) := by
  classical
  set l := hb.repr ⟨y, hy⟩ with hl
  have hyK : y ∈ Submodule.span K (((↑) : s → F) '' ↑l.support) := by
    by_contra hn
    let e := l.support.equivFin.symm
    let x : Fin l.support.card → F := fun j => ((e j : s) : F)
    have hrange : Set.range x = ((↑) : s → F) '' ↑l.support := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e j, (e j).2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨l.support.equivFin ⟨i, hi⟩, by simp [x, e]⟩
    have hxΩ : LinearIndependent Ω x :=
      hb.comp (fun j => (e j : s)) (fun j j' h => e.injective (Subtype.ext h))
    have hxK : LinearIndependent K x := hxΩ.restrict_scalars' K
    have hcons : LinearIndependent K (Fin.cons y x : Fin (l.support.card + 1) → F) :=
      linearIndependent_finCons.2 ⟨hxK, by rwa [hrange]⟩
    have hmem : ∀ j, (Fin.cons y x : Fin (l.support.card + 1) → F) j ∈ F₀ := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hyF
      · simpa [x] using hs (↑(e j) : s).2
    have hcΩ := hlin _ _ hmem hcons
    rw [linearIndependent_finCons] at hcΩ
    apply hcΩ.2
    rw [hrange, Finsupp.mem_span_image_iff_linearCombination]
    refine ⟨l, Finsupp.mem_supported_support _ _, ?_⟩
    rw [hl, hb.linearCombination_repr]
  obtain ⟨lK, -, hlK⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hyK
  have hlK' : l = lK.mapRange (algebraMap K Ω) (map_zero _) := by
    rw [hl]
    apply hb.repr_eq
    show _ = y
    rw [← hlK]
    simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, algebraMap_smul]
  rw [hlK']
  exact ⟨lK i, by simp⟩

end BaseFieldCoordinates
end G
end PadicSections
