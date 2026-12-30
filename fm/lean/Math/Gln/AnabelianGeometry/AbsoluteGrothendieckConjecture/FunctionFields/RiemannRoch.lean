import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Adeles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch.Main

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem eq_genus_of_isRiemannGenus {γ : ℤ} (hγ : IsRiemannGenus k F γ) : γ = gen k F := by
  have h := (finrank_weilForms_eq_dim_sub_deg_add_genus_sub_one hγ 0).2
  rw [← dm_WW_eq_finrank_OmD, dim_riemannRoch_zero, deg_zero] at h
  unfold gen
  omega

theorem dim_sub_dim_forms_eq_deg_add_one_sub_genus (D : Dv k F) : (dm k (LL D) : ℤ) - dm k (WW D) = deg D + 1 - gen k F := by
  obtain ⟨γ, hγ⟩ := riemann (k := k) (F := F)
  have h := (finrank_weilForms_eq_dim_sub_deg_add_genus_sub_one hγ D).2
  rw [← dm_WW_eq_finrank_OmD] at h
  rw [← eq_genus_of_isRiemannGenus hγ]
  omega

theorem deg_form_divisor_one : deg (dw k (1 : F)) = 2 * (gen k F : ℤ) - 2 := by
  have h := dim_sub_dim_forms_eq_deg_add_one_sub_genus (dw k (1 : F))
  rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, sub_self, dim_riemannRoch_zero] at h
  have h2 : gen k F = dm k (LL (dw k (1 : F))) := by
    unfold gen
    rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, sub_zero]
  rw [← h2] at h
  omega

theorem deg_form_divisor_of_ne_zero {f : F} (hf : f ≠ 0) : deg (dw k f) = 2 * (gen k F : ℤ) - 2 := by
  have e : dw k f = dv k f + dw k (1 : F) := Finsupp.ext fun V => by
    rw [Finsupp.add_apply, form_divisor_apply_eq_formOrder, principal_divisor_apply_eq_ord, form_divisor_apply_eq_formOrder, ordw_eq_ord_add_ordw_one V hf]
  rw [e, deg_add, deg_principal_divisor_eq_zero₂, deg_form_divisor_one, zero_add]

theorem rr : RiemannRochTheorem k F := fun D => ⟨riemannRochSpace_finiteDimensional D, finiteDimensional_WS D, dim_sub_dim_forms_eq_deg_add_one_sub_genus D, fun f hf => by
  refine ⟨?_, ?_⟩
  · have h := deg_principal_divisor_eq_zero₂ (k := k) f
    rw [deg_eq_finsum] at h
    simpa only [principal_divisor_apply_eq_ord] using h
  · have h := deg_form_divisor_of_ne_zero (k := k) hf
    rw [deg_eq_finsum] at h
    simpa only [form_divisor_apply_eq_formOrder] using h⟩

theorem riemann_roch₂ (D : Dv k F) : (dm k (LL D) : ℤ) - dm k (WW D) = deg D + 1 - gen k F := (rr D).2.2.1

theorem deg_form_divisor_eq_two_genus_sub_two {f : F} (hf : f ≠ 0) : deg (dw k f) = 2 * (gen k F : ℤ) - 2 := deg_form_divisor_of_ne_zero hf

theorem riemann_roch_of_large_deg {D : Dv k F} (h : 2 * (gen k F : ℤ) - 1 ≤ deg D) :
    dm k (WW D) = 0 ∧ (dm k (LL D) : ℤ) = deg D + 1 - gen k F := by
  have h0 : dm k (WW D) = 0 := by
    rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub]
    apply dim_riemannRoch_eq_zero_of_deg_neg
    rw [deg_sub, deg_form_divisor_one]
    omega
  refine ⟨h0, ?_⟩
  have := dim_sub_dim_forms_eq_deg_add_one_sub_genus D
  rw [h0] at this
  omega

theorem isRiemannGenus_genus : IsRiemannGenus k F (gen k F) := by
  obtain ⟨γ, hγ⟩ := riemann (k := k) (F := F)
  rw [← eq_genus_of_isRiemannGenus hγ]
  exact hγ

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
