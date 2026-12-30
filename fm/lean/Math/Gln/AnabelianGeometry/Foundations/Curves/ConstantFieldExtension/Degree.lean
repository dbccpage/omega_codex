import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Irreducibility

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem constantExtension_finrank_eq (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] (m : ℕ) bl
    (hK : B.IsFunField ka K) (hC : Cx1 ka K ka' K' m bl) (hm : 1 ≤ m) :
    Module.finrank K K' = m ∧ FiniteDimensional K K' ∧ Module.finrank ka ka' = m := by
  obtain ⟨hcard, -, hc, hcl, -⟩ := hC
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  haveI : FiniteDimensional ka ka' := Module.Finite.of_finite
  have hdeg : Module.finrank ka ka' = m := by
    apply Nat.pow_right_injective hq
    simp only [← Module.natCard_eq_pow_finrank, hcard]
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
  have hmp : minpoly ka θ' = minpoly ka θ :=
    minpoly.algebraMap_eq (algebraMap ka' K').injective θ
  have hirr := irreducible_map_of_algebraically_closed_in hK.2.2 (minpoly.monic hint) (minpoly.irreducible hint)
  have hroot : aeval θ' ((minpoly ka θ').map (algebraMap ka K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval ka _
  have hmK : minpoly K θ' = (minpoly ka θ').map (algebraMap ka K) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot ((minpoly.monic hint).map _)).symm
  have hfa : Module.finrank ka ka' = (minpoly ka θ).natDegree := by
    rw [← IntermediateField.adjoin.finrank hiθ, hθ, IntermediateField.finrank_top']
  have hfK : Module.finrank K E = m := by
    rw [IntermediateField.adjoin.finrank hintK, hmK, natDegree_map, hmp, ← hfa, hdeg]
  have hfin : Module.finrank K K' = m := by
    rw [← hfK, hE, IntermediateField.finrank_top']
  exact ⟨hfin, Module.finite_of_finrank_pos (by omega), hdeg⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
