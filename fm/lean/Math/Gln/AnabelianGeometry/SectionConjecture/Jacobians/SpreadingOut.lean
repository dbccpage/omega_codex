import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MainClauses.AbelianCuspForms

theorem spread : ∀ (K κ : Type) [Field K] [CharZero K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (B : AbelianVariety κ) (T : Finset κ),
    ∃ (L : IntermediateField K κ) (A : AbelianVariety L) (pr : B.X.left ⟶ A.X.left), FiniteDimensional K L ∧ IsGalois K L ∧ ↑T ⊆ (L : Set κ) ∧
      IsBaseChange (algebraMap L κ) A.X B.X pr := by
  intro K κ _ _ _ _ _ B T
  classical
  obtain ⟨R, 𝒳, π, ⟨S, hS⟩, hπ⟩ := PModel.exists_spread B
  have : IsGalois K κ := {}
  let M := FiniteGaloisIntermediateField.adjoin K ((S ∪ T : Finset κ) : Set κ)
  have hM : ((S ∪ T : Finset κ) : Set κ) ⊆ M.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K _
  have hR : ∀ x ∈ R, x ∈ M.toIntermediateField := fun x hx =>
    Algebra.adjoin_le (S := subalgebraOfSubring M.toIntermediateField.toSubring) (fun y hy => hM (Finset.mem_union_left _ hy)) (hS ▸ hx)
  let i : R →+* M.toIntermediateField := (algebraMap R κ).codRestrict M.toIntermediateField fun x => hR x x.2
  obtain ⟨A, p, hp, -⟩ := base_change.1 R M.toIntermediateField i 𝒳.X
  obtain ⟨pr, hpr⟩ := PModel.exists_cancel (algebraMap M.toIntermediateField κ) (q := π) hp hπ
  exact ⟨M.toIntermediateField, A, pr, inferInstance, inferInstance, fun y hy => hM (Finset.mem_union_right _ hy), hpr⟩

end SectionsAndComplements.Jac
