import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Irreducibility
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Degree

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem constantExtension_isGalois (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] (m : ℕ) bl
    (hK : B.IsFunField ka K) (hC : Cx1 ka K ka' K' m bl) (hm : 1 ≤ m) :
    IsGalois K K' := by
  obtain ⟨-, hfd, -⟩ := constantExtension_finrank_eq ka K ka' K' m bl hK hC hm
  obtain ⟨hcard, -, hc, hcl, -⟩ := hC
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  haveI : FiniteDimensional ka ka' := Module.Finite.of_finite
  letI : Algebra ka K' := ((algebraMap K K').comp (algebraMap ka K)).toAlgebra
  haveI : IsScalarTower ka K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ka ka' K' := IsScalarTower.of_algebraMap_eq (fun a => hc a)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ka ka'
  have hiθ : IsIntegral ka θ := IsIntegral.of_finite ka θ
  set θ' := algebraMap ka' K' θ with hθ'
  have hint : IsIntegral ka θ' := hiθ.algebraMap
  have hintK : IsIntegral K θ' := hint.tower_top
  set E := IntermediateField.adjoin K {θ'}
  have hθE : θ' ∈ E := IntermediateField.mem_adjoin_simple_self K θ'
  have hsub : IntermediateField.adjoin ka {θ} ≤
      (E.restrictScalars ka).comap (IsScalarTower.toAlgHom ka ka' K') := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    rw [Set.mem_singleton_iff.1 hs]
    exact hθE
  have hE : E = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) ≤
        E.toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact E.algebraMap_mem c
      · have hc' : c ∈ IntermediateField.adjoin ka {θ} := by rw [hθ]; trivial
        exact hsub hc'
    rw [hcl] at hle
    rw [eq_top_iff]
    intro b _
    exact hle (Subfield.mem_top b)
  set f := minpoly ka θ
  have hmp : minpoly ka θ' = f := minpoly.algebraMap_eq (algebraMap ka' K').injective θ
  have hfs : f.Separable := Algebra.IsSeparable.isSeparable ka θ
  have hf0 : f ≠ 0 := minpoly.ne_zero hiθ
  have hmapeq : (f.map (algebraMap ka K)).map (algebraMap K K') =
      (f.map (algebraMap ka ka')).map (algebraMap ka' K') := by
    rw [Polynomial.map_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  haveI hsp : IsSplittingField K K' (f.map (algebraMap ka K)) := by
    constructor
    · rw [hmapeq]
      exact (Normal.splits inferInstance θ).map (algebraMap ka' K')
    · rw [eq_top_iff]
      have h1 : Algebra.adjoin K {θ'} = ⊤ := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hintK.isAlgebraic]
        show E.toSubalgebra = ⊤
        rw [hE]; rfl
      rw [← h1]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, Polynomial.mem_rootSet]
      refine ⟨(Polynomial.map_ne_zero_iff (algebraMap ka K).injective).2 hf0, ?_⟩
      rw [Polynomial.aeval_map_algebraMap, ← hmp]
      exact minpoly.aeval ka θ'
  exact IsGalois.of_separable_splitting_field (p := f.map (algebraMap ka K)) (hfs.map)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
