import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.FiniteDimensional

noncomputable section
namespace PadicSections
namespace G

open PadicSections.B

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  {H : Subgroup (Gal ka K l)} {k : Type} [Field k] [Algebra k (FixedFieldInfDelta H)]

theorem fg_top_fixedField_of_isOpenSub (hK : IsFunField ka K) (hH : IsOpenSub H) (hk : TIsConst H k) :
    (⊤ : IntermediateField k (FixedFieldInfDelta H)).FG := by
  haveI := finiteDimensional_extendScalars_constantFieldExtension (H := H) hH
  set C := constantFieldExtension₂ ka K l
  set L' := IntermediateField.extendScalars (constantFieldExtension_le_fixedField (H := H))
  obtain ⟨B, hBfin, hBL⟩ := IntermediateField.fg_def.1 (intermediateField_fg_of_finiteDimensional₂ L')
  obtain ⟨⟨T, hT⟩, -, -⟩ := hK
  let G : Set (FixedFieldInfDelta H) := (algebraMap K (FixedFieldInfDelta H)) '' (T : Set K) ∪ Subtype.val ⁻¹' B
  have hG : G.Finite := (T.finite_toSet.image _).union (hBfin.preimage Subtype.val_injective.injOn)
  refine IntermediateField.fg_def.2 ⟨G, hG, ?_⟩
  rw [eq_top_iff]
  intro z _
  set J := IntermediateField.adjoin k G
  have hKJ : ∀ w : K, algebraMap K (FixedFieldInfDelta H) w ∈ J := by
    let P : IntermediateField ka K := ((J.toSubfield).comap (algebraMap K (FixedFieldInfDelta H))).toIntermediateField
      (fun c => by
        obtain ⟨c', hc'⟩ := algebraMap_mem_range_of_isConst (H := H) hk c
        show algebraMap K (FixedFieldInfDelta H) (algebraMap ka K c) ∈ J
        rw [← hc']
        exact J.algebraMap_mem c')
    have hTP : (⊤ : IntermediateField ka K) ≤ P := by
      rw [← hT, IntermediateField.adjoin_le_iff]
      intro t ht
      exact IntermediateField.subset_adjoin k G (Or.inl ⟨t, ht, rfl⟩)
    intro w
    exact hTP (IntermediateField.mem_top (x := w))
  let JM : IntermediateField K (M ka K l) :=
    ((J.toSubfield).map (algebraMap (FixedFieldInfDelta H) (M ka K l))).toIntermediateField
      (fun w => ⟨algebraMap K (FixedFieldInfDelta H) w, hKJ w, rfl⟩)
  have hCJ : C ≤ JM := by
    show IntermediateField.adjoin K {x : M ka K l | IsConstM x} ≤ JM
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hxL : x ∈ FixedFieldInfDelta H := constantFieldExtension_le_fixedField (H := H) (IntermediateField.subset_adjoin K _ hx)
    obtain ⟨c, hc⟩ := (hk ⟨x, hxL⟩).2 hx
    refine ⟨⟨x, hxL⟩, ?_, rfl⟩
    show (⟨x, hxL⟩ : FixedFieldInfDelta H) ∈ J
    rw [← hc]
    exact J.algebraMap_mem c
  have hLJ : L' ≤ IntermediateField.extendScalars hCJ := by
    rw [← hBL, IntermediateField.adjoin_le_iff]
    intro b hb
    have hbL : b ∈ FixedFieldInfDelta H := by
      have : b ∈ L' := hBL ▸ IntermediateField.subset_adjoin C B hb
      exact this
    exact ⟨⟨b, hbL⟩, IntermediateField.subset_adjoin k G (Or.inr hb), rfl⟩
  obtain ⟨j, hj, hjz⟩ := hLJ (show (z : M ka K l) ∈ L' from z.2)
  have : j = z := Subtype.ext hjz
  exact this ▸ hj

end

theorem tFunLeaf : TFunLeaf := by
  intro ka K _ _ _ _ l hK H hH k _ _ hk
  obtain ⟨x0, hx0, hxalg⟩ := hK.2.1
  exact ⟨fg_top_fixedField_of_isOpenSub hK hH hk,
    ⟨algebraMap K (FixedFieldInfDelta H) x0, transcendental_algebraMap_fixedField hk x0 hx0, isAlgebraic_adjoin_fixedField hk x0 hxalg⟩,
    mem_range_algebraMap_fixedField_of_isAlgebraic hk⟩

end G
end PadicSections
