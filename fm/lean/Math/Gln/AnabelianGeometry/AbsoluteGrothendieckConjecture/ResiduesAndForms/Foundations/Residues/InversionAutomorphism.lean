import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Twist

variable (k : Type*) [Field k]

theorem fin_transcendental_inv : Transcendental k (RatFunc.X⁻¹ : RatFunc k) :=
  fun h => RatFunc.transcendental_X (K := k) (IsAlgebraic.inv_iff.1 h)

theorem fin_aeval_injective :
    Function.Injective (aeval (RatFunc.X⁻¹ : RatFunc k) : k[X] →ₐ[k] RatFunc k) :=
  transcendental_iff_injective.1 (fin_transcendental_inv k)

def fin_invHom : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (aeval (RatFunc.X⁻¹ : RatFunc k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (fin_aeval_injective k))

theorem fin_invHom_alg (f : k[X]) :
    fin_invHom k (algebraMap k[X] (RatFunc k) f) = aeval (RatFunc.X⁻¹ : RatFunc k) f := by
  have h := RatFunc.liftAlgHom_apply_div (aeval (RatFunc.X⁻¹ : RatFunc k))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (fin_aeval_injective k)) f 1
  simp only [map_one, div_one] at h
  exact h

theorem fin_invHom_X : fin_invHom k RatFunc.X = RatFunc.X⁻¹ := by
  have h := fin_invHom_alg k Polynomial.X
  rwa [RatFunc.algebraMap_X, aeval_X] at h

theorem fin_invHom_aeval (a : k[X]) :
    fin_invHom k (aeval (RatFunc.X⁻¹ : RatFunc k) a) = algebraMap k[X] (RatFunc k) a := by
  rw [← Polynomial.aeval_algHom_apply, map_inv₀, fin_invHom_X, inv_inv,
    RatFunc.aeval_X_left_eq_algebraMap]

theorem fin_invHom_invHom (g : RatFunc k) : fin_invHom k (fin_invHom k g) = g := by
  conv_rhs => rw [← RatFunc.num_div_denom g]
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, map_div₀, fin_invHom_alg, fin_invHom_alg, fin_invHom_aeval, fin_invHom_aeval]

def fin_inv : RatFunc k ≃+* RatFunc k :=
  (AlgEquiv.ofAlgHom (fin_invHom k) (fin_invHom k) (AlgHom.ext fun g => fin_invHom_invHom k g)
    (AlgHom.ext fun g => fin_invHom_invHom k g)).toRingEquiv

theorem fin_inv_apply (g : RatFunc k) : fin_inv k g = fin_invHom k g := rfl

theorem fin_inv_X : fin_inv k RatFunc.X = RatFunc.X⁻¹ := fin_invHom_X k

theorem fin_inv_C (c : k) :
    fin_inv k (algebraMap k (RatFunc k) c) = algebraMap k (RatFunc k) c :=
  (fin_invHom k).commutes c

theorem fin_inv_inv (g : RatFunc k) : fin_inv k (fin_inv k g) = g := fin_invHom_invHom k g

theorem fin_inv_alg (f : k[X]) :
    fin_inv k (algebraMap k[X] (RatFunc k) f) = aeval (RatFunc.X⁻¹ : RatFunc k) f :=
  fin_invHom_alg k f

variable {k}

theorem fin_inv_poly {F : Type*} [Field F] (ψ : RatFunc k →+* F) (f : k[X]) :
    ψ (fin_inv k (algebraMap k[X] (RatFunc k) f)) =
      eval₂ (ψ.comp (algebraMap k (RatFunc k))) (ψ RatFunc.X)⁻¹ f := by
  rw [fin_inv_alg, aeval_def, hom_eval₂, map_inv₀]

theorem fin_finiteDimensional {F : Type*} [Field F] [inst : Algebra (RatFunc k) F]
    [hfin : FiniteDimensional (RatFunc k) F] (e : RatFunc k ≃+* RatFunc k) :
    letI : Algebra (RatFunc k) F := ((algebraMap (RatFunc k) F).comp e.toRingHom).toAlgebra
    FiniteDimensional (RatFunc k) F := by
  let A : Algebra (RatFunc k) F := ((algebraMap (RatFunc k) F).comp e.toRingHom).toAlgebra
  refine @Module.Finite.of_equiv_equiv (RatFunc k) F (RatFunc k) F _ _ _ _ inst A e.symm
    (RingEquiv.refl F) ?_ hfin
  refine RingHom.ext fun x => ?_
  change @algebraMap (RatFunc k) F _ _ inst (e (e.symm x)) = @algebraMap (RatFunc k) F _ _ inst x
  rw [RingEquiv.apply_symm_apply]

end Twist

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
