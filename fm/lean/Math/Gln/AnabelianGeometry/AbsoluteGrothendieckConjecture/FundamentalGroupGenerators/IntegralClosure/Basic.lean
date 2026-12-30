import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
open Polynomial
noncomputable section

variable (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]

abbrev polAlg : Algebra ℂ[X] L := ((algebraMap (RatFunc ℂ) L).comp (algebraMap ℂ[X] (RatFunc ℂ))).toAlgebra

attribute [local instance 10] polAlg

theorem polAlg_apply (p : ℂ[X]) :
    algebraMap ℂ[X] L p = algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) p) := rfl

instance polTow : IsScalarTower ℂ[X] (RatFunc ℂ) L := ⟨fun a b z => by
  have h : a • b = algebraMap ℂ[X] (RatFunc ℂ) a * b := Algebra.smul_def a b
  rw [h, Algebra.smul_def (algebraMap ℂ[X] (RatFunc ℂ) a * b) z, Algebra.smul_def a (b • z),
    Algebra.smul_def b z, map_mul, mul_assoc, polAlg_apply]⟩

instance polTow' : IsScalarTower ℂ ℂ[X] L := IsScalarTower.of_algebraMap_eq fun c => by
  rw [polAlg_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

def PolynomialIntegralClosure₂ : Subalgebra ℂ L := (integralClosure ℂ[X] L).restrictScalars ℂ

variable {L}

theorem mem_polynomialIntegralClosure_iff {z : L} : z ∈ PolynomialIntegralClosure₂ L ↔ IsIntegral ℂ[X] z := Iff.rfl

variable (L)

theorem algebraMap_ratFunc_X_eq_algebraMap_X : algebraMap (RatFunc ℂ) L RatFunc.X = algebraMap ℂ[X] L X := by
  rw [polAlg_apply, RatFunc.algebraMap_X]

def xg : PolynomialIntegralClosure₂ L := ⟨algebraMap (RatFunc ℂ) L RatFunc.X, by rw [mem_polynomialIntegralClosure_iff, algebraMap_ratFunc_X_eq_algebraMap_X]; exact isIntegral_algebraMap⟩

theorem coe_aeval (p : ℂ[X]) : ((aeval (xg L) p : PolynomialIntegralClosure₂ L) : L) = algebraMap ℂ[X] L p := by
  rw [aeval_subalgebra_coe]
  show aeval (algebraMap (RatFunc ℂ) L RatFunc.X) p = _
  rw [algebraMap_ratFunc_X_eq_algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]

theorem val_comp_aeval : (PolynomialIntegralClosure₂ L).val.toRingHom.comp (aeval (xg L) : ℂ[X] →ₐ[ℂ] PolynomialIntegralClosure₂ L).toRingHom =
    algebraMap ℂ[X] L := RingHom.ext fun p => coe_aeval L p

theorem coe_ev (f : PolynomialIntegralClosure₂ L) (q : ℂ[X][X]) : ((ev (xg L) f q : PolynomialIntegralClosure₂ L) : L) = aeval (f : L) q := by
  unfold ev
  have := hom_eval₂ q (aeval (xg L) : ℂ[X] →ₐ[ℂ] PolynomialIntegralClosure₂ L).toRingHom (PolynomialIntegralClosure₂ L).val.toRingHom f
  rw [val_comp_aeval] at this
  rw [aeval_def]
  exact this

variable {L}

theorem int_map (g : L ≃ₐ[RatFunc ℂ] L) {z : L} (hz : z ∈ PolynomialIntegralClosure₂ L) : g z ∈ PolynomialIntegralClosure₂ L :=
  mem_polynomialIntegralClosure_iff.2 ((mem_polynomialIntegralClosure_iff.1 hz).map ((g : L →ₐ[RatFunc ℂ] L).restrictScalars ℂ[X]))

theorem gal_C (g : L ≃ₐ[RatFunc ℂ] L) (c : ℂ) : g (algebraMap ℂ L c) = algebraMap ℂ L c := by
  rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) L, AlgEquiv.commutes]

def integralClosureGaloisAut (g : L ≃ₐ[RatFunc ℂ] L) : PolynomialIntegralClosure₂ L ≃ₐ[ℂ] PolynomialIntegralClosure₂ L where
  toFun f := ⟨g (f : L), int_map g f.2⟩
  invFun f := ⟨g.symm (f : L), int_map g.symm f.2⟩
  left_inv f := Subtype.ext (g.symm_apply_apply (f : L))
  right_inv f := Subtype.ext (g.apply_symm_apply (f : L))
  map_mul' a b := Subtype.ext (map_mul g (a : L) b)
  map_add' a b := Subtype.ext (map_add g (a : L) b)
  commutes' c := Subtype.ext (gal_C g c)

variable (L)

def rho : (L ≃ₐ[RatFunc ℂ] L) →* (PolynomialIntegralClosure₂ L ≃ₐ[ℂ] PolynomialIntegralClosure₂ L) where
  toFun := integralClosureGaloisAut
  map_one' := AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => Subtype.ext rfl

variable {L}

theorem coe_rho (g : L ≃ₐ[RatFunc ℂ] L) (f : PolynomialIntegralClosure₂ L) : (rho L g f : L) = g (f : L) := rfl

theorem rho_x (g : L ≃ₐ[RatFunc ℂ] L) : rho L g (xg L) = xg L := Subtype.ext (AlgEquiv.commutes g _)

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
