import Mathlib

noncomputable section

open Classical IntermediateField IntermediateField.algebraAdjoinAdjoin

namespace PadicSections.G.TrdegFractionField

theorem trdeg_frac (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (S : Set Ω) :
    Algebra.trdeg F (IntermediateField.adjoin F S) = Algebra.trdeg F (Algebra.adjoin F S) := by
  have : FaithfulSMul F (Algebra.adjoin F S) :=
    (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (Algebra.adjoin F S)).injective
  have e := trdeg_add_eq F (Algebra.adjoin F S) (A := IntermediateField.adjoin F S)
  rw [trdeg_eq_zero (R := Algebra.adjoin F S) (A := IntermediateField.adjoin F S), add_zero] at e
  exact e.symm

end PadicSections.G.TrdegFractionField
