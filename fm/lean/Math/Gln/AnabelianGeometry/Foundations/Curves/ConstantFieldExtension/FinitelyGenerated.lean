import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {ka K ka' K' : Type} [Field ka] [Field K] [Field ka'] [Field K']
    [Algebra ka K] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] [Algebra ka K']
    [IsScalarTower ka K K'] [IsScalarTower ka ka' K']

theorem eq_top_of_closure_range_union_eq_top
    (hcl : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤)
    (T : IntermediateField ka' K') (hT : ∀ c : K, algebraMap K K' c ∈ T) : T = ⊤ := by
  have hle : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) ≤
      T.toSubfield := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact hT c
    · exact T.algebraMap_mem c
  rw [hcl] at hle
  rw [eq_top_iff]
  intro b _
  exact hle (Subfield.mem_top b)

theorem algebraMap_mem_of_mem_adjoin₂ (S : Set K) (T : IntermediateField ka' K')
    (hS : ∀ s ∈ S, algebraMap K K' s ∈ T) :
    ∀ c ∈ IntermediateField.adjoin ka S, algebraMap K K' c ∈ T := by
  have : IntermediateField.adjoin ka S ≤
      (T.restrictScalars ka).comap (IsScalarTower.toAlgHom ka K K') := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    exact hS s hs
  intro c hc
  exact this hc

theorem constantExtension_fg_and_transcendental [Algebra.IsAlgebraic ka ka']
    (hcl : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤)
    (hK : B.IsFunField ka K) :
    (⊤ : IntermediateField ka' K').FG ∧ ∃ x : K', Transcendental ka' x ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin ka' {x}) K' := by
  obtain ⟨⟨S, hS⟩, ⟨x, hx, hxa⟩, -⟩ := hK
  refine ⟨⟨S.image (algebraMap K K'), ?_⟩, algebraMap K K' x, ?_, ?_⟩
  · apply eq_top_of_closure_range_union_eq_top hcl
    intro c
    have hc : c ∈ IntermediateField.adjoin ka (S : Set K) := by rw [hS]; trivial
    refine algebraMap_mem_of_mem_adjoin₂ _ _ (fun s hs => ?_) c hc
    apply IntermediateField.subset_adjoin
    simp only [Finset.coe_image]
    exact Set.mem_image_of_mem _ hs
  · intro halg
    apply hx
    have h2 : IsAlgebraic ka (algebraMap K K' x) := halg.restrictScalars ka
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ka K K')
      (algebraMap K K').injective).1 h2
  · set T := IntermediateField.adjoin ka' {algebraMap K K' x}
    have hxT : algebraMap K K' x ∈ T := IntermediateField.mem_adjoin_simple_self ka' _
    have hmem : ∀ c ∈ IntermediateField.adjoin ka {x}, algebraMap K K' c ∈ T :=
      algebraMap_mem_of_mem_adjoin₂ {x} T (fun s hs => by rw [Set.mem_singleton_iff.1 hs]; exact hxT)
    let ψ : IntermediateField.adjoin ka {x} →+* T :=
      ((algebraMap K K').comp (algebraMap (IntermediateField.adjoin ka {x}) K)).codRestrict T
        (fun c => hmem c.1 c.2)
    have hψ : (algebraMap T K').comp ψ =
        (algebraMap K K').comp (algebraMap (IntermediateField.adjoin ka {x}) K) := by
      ext c; rfl
    let A := algebraicClosure T K'
    have hA : ∀ c : K, algebraMap K K' c ∈ A := by
      intro c
      rw [mem_algebraicClosure_iff]
      exact (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin ka {x}) c).ringHom_of_comp_eq
        ψ (algebraMap K K') ψ.injective hψ
    have hle : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) ≤
        A.toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact hA c
      · show algebraMap ka' K' c ∈ A
        rw [mem_algebraicClosure_iff, IsScalarTower.algebraMap_apply ka' T K']
        exact isAlgebraic_algebraMap _
    rw [hcl] at hle
    exact ⟨fun b => (mem_algebraicClosure_iff).1 (hle (Subfield.mem_top b))⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
