import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.SpinMatrices

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCliffordRelations
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.CliffordSpinMatrices

theorem main : GeneralLinearForms.SpinorGroup.St_rel := fun _R _ _n =>
  { ff := fun i j => ⟨ff i j, fM_mul_self_eq_zero i⟩
    ee := fun i j => ⟨ee i j, eM_mul_self i⟩
    ef := fun i j => ef i j
    pm := ⟨pM_mul_self, fun i => ⟨pM_mul_eM_eq_neg i, pM_mul_fM_eq_neg i⟩⟩
    vacuumVectorRelations := ⟨eM_row_empty, pM_oo_row_eq_single, orderedProduct_fM_row_empty⟩
    co := fun x y t A hA => co x y t A hA }

end GeneralLinearForms.Proofs₂.SpinorCliffordRelations
