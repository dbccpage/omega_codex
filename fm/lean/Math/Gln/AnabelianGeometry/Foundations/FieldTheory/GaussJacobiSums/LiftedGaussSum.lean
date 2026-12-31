import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.MinimalPolynomialFibres

noncomputable section

namespace PadicSections
namespace G
namespace HasseDavenportLift

open Polynomial Finset IntermediateField
open scoped Classical

variable {F F' R : Type} [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']
  [CommRing R]

theorem value_eq (χ : MulChar F R) (ψ : AddChar F R) (x : F') :
    lam χ ψ (minpoly F x) ^ (Module.finrank F F' / (minpoly F x).natDegree) =
      ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) := by
  have := finiteDimensional_finite_field_extension (F := F) (F' := F')
  have hx := isIntegral_finite_field_extension (F := F) x
  set k := Module.finrank F⟮x⟯ F' with hk
  have hm : Module.finrank F F' = (minpoly F x).natDegree * k := by
    rw [← adjoin.finrank hx, Module.finrank_mul_finrank]
  have hd : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx
  rw [hm, Nat.mul_div_cancel_left _ hd]
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, Algebra.norm_eq_norm_adjoin F x]
  have hn : Algebra.norm F (AdjoinSimple.gen F x) =
      (-1) ^ (minpoly F x).natDegree * (minpoly F x).coeff 0 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hx)
    rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim] at this
    exact this
  rw [hn, ← hk]
  unfold lam
  rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← map_pow]

theorem lift_gauss (χ : MulChar F R) (ψ : AddChar F R) :
    gaussSum (MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm F (S := F')))))
        (ψ.compAddMonoidHom (Algebra.trace F F').toAddMonoidHom) =
      ∑ x : F', ψ (Algebra.trace F F' x) * χ (Algebra.norm F x) := by
  have := finiteDimensional_finite_field_extension (F := F) (F' := F')
  unfold gaussSum
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [AddChar.compAddMonoidHom_apply, mul_comm]
  congr 1
  by_cases h0 : x = 0
  · subst h0
    rw [MulChar.map_nonunit _ not_isUnit_zero, Algebra.norm_zero, MulChar.map_zero]
  · have := MulChar.ofUnitHom_coe (χ.toUnitHom.comp (Units.map (Algebra.norm F (S := F'))))
      (Units.mk0 x h0)
    rw [Units.val_mk0] at this
    rw [this, MonoidHom.comp_apply, MulChar.coe_toUnitHom, Units.coe_map, Units.val_mk0]

end HasseDavenportLift
end G
end PadicSections
