import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford.DimensionAdditivity

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem cl_lat (D E : Dv k F) : dm k (LL D) + dm k (LL E) ≤ dm k (LL (D ⊓ E)) + dm k (LL (D ⊔ E)) := by
  haveI := riemannRochSpace_finiteDimensional D; haveI := riemannRochSpace_finiteDimensional E; haveI := riemannRochSpace_finiteDimensional (D ⊓ E); haveI := riemannRochSpace_finiteDimensional (D ⊔ E)
  have h1 : RiemannRochSubspace₄ D ⊓ RiemannRochSubspace₄ E ≤ RiemannRochSubspace₄ (D ⊓ E) := by
    rintro f ⟨hD, hE⟩
    by_cases hf : f = 0
    · rw [hf]; exact Submodule.zero_mem _
    rw [mem_riemannRochSpace_iff₆]; right; intro V
    have a := cl_ord_of_mem hD hf V; have b := cl_ord_of_mem hE hf V
    rw [Finsupp.inf_apply]
    rcases le_total (D V) (E V) with h | h
    · rw [inf_eq_left.mpr h]; exact a
    · rw [inf_eq_right.mpr h]; exact b
  have h2 : RiemannRochSubspace₄ D ⊔ RiemannRochSubspace₄ E ≤ RiemannRochSubspace₄ (D ⊔ E) := sup_le (riemannRochSpace_mono₁₁ le_sup_left) (riemannRochSpace_mono₁₁ le_sup_right)
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq (RiemannRochSubspace₄ D) (RiemannRochSubspace₄ E)
  have e2 := Submodule.finrank_mono h1
  have e3 := Submodule.finrank_mono h2
  rw [dim_eq_finrank_riemannRochSpace, dim_eq_finrank_riemannRochSpace, dim_eq_finrank_riemannRochSpace, dim_eq_finrank_riemannRochSpace]; omega

theorem cl_i (D : Dv k F) : dm k (WW D) = dm k (LL (dw k (1 : F) - D)) := by rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub]

theorem cl_gen : gen k F = dm k (LL (dw k (1 : F))) := by unfold gen; rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, sub_zero]

theorem deg_canonical_eq_two_genus_sub_two : deg (dw k (1 : F)) = 2 * (gen k F : ℤ) - 2 := deg_form_divisor_eq_two_genus_sub_two one_ne_zero

theorem cl_deg_nonneg {D : Dv k F} (h : 0 < dm k (LL D)) : 0 ≤ deg D := by
  by_contra hc; push_neg at hc; have := dim_riemannRoch_eq_zero_of_deg_neg hc; omega

theorem principal_of_deg_zero_of_dim_pos {E : Dv k F} (hd : deg E = 0) (hl : 0 < dm k (LL E)) :
    ∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, ord V f = -E V := by
  obtain ⟨f, hf0, hf⟩ := (dim_riemannRoch_pos_iff E).mp hl
  refine ⟨f, hf0, fun V => ?_⟩
  have hle : (0 : Dv k F) ≤ E + dv k f := cl_le fun V => by
    simp only [Finsupp.coe_add, Pi.add_apply, principal_divisor_apply_eq_ord, Finsupp.coe_zero, Pi.zero_apply]
    have := hf V; omega
  have := eq_of_le_of_deg hle (by rw [deg_add, deg_principal_divisor_eq_zero₂, hd, deg_zero, add_zero])
  have h2 := congrArg (fun D : Dv k F => D V) this
  simp only [Finsupp.coe_add, Pi.add_apply, principal_divisor_apply_eq_ord, Finsupp.coe_zero, Pi.zero_apply] at h2
  omega

theorem cliffordInequality_holds : CliffordInequality k F := by
  intro D hl hi
  rw [cl_i] at hi
  have h1 := cl_add hl hi
  have e : D + (dw k (1 : F) - D) = dw k (1 : F) := by abel
  rw [e, ← cl_gen] at h1
  have h2 := riemann_roch₂ D
  rw [cl_i] at h2
  omega

def cliffordEqualityAlternatives (D : Dv k F) : Prop :=
  (∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, ord V f = -D V) ∨ (∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, formOrder₂ V f = D V) ∨
    IsHyperelliptic₂ k F

theorem cl_single_apply_nonneg (P V : Place k F) : 0 ≤ (Finsupp.single P (1 : ℤ)) V := by
  classical
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
