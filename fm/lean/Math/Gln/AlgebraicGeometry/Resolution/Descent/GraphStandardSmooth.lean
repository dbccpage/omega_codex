import Mathlib
import Gln.AlgebraicGeometry.Resolution.Descent.Graph

universe u

namespace Hironaka

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

abbrev graphMinorDet [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) :
    GraphAlgebra f :=
  graphEquiv f (minorMatrix f v).det

abbrev GraphAway [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) : Type u :=
  Localization.Away (graphMinorDet f v)

theorem isUnit_algebraMap_graphMinorDet [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsUnit (algebraMap (GraphAlgebra f) (GraphAway f v) (graphMinorDet f v)) :=
  IsLocalization.map_units (M := Submonoid.powers (graphMinorDet f v)) (GraphAway f v)
    ⟨graphMinorDet f v, Submonoid.mem_powers _⟩

theorem isUnit_algebraMap_jacobian [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    IsUnit (algebraMap (GraphAlgebra f) (GraphAway f v)
      (graphPreSubmersivePresentation f v hv).jacobian) := by
  rw [graphPreSubmersivePresentation_jacobian, map_mul, map_pow, map_neg, map_one]
  exact ((isUnit_one.neg).pow _).mul (isUnit_algebraMap_graphMinorDet f v)

private def graphAwayLoc [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Algebra.SubmersivePresentation (GraphAlgebra f) (GraphAway f v) Unit Unit :=
  Algebra.SubmersivePresentation.localizationAway (S := GraphAway f v) (r := graphMinorDet f v)

private def graphAwayPre [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (GraphAway f v) (Unit ⊕ σ) (Unit ⊕ τ) :=
  Algebra.PreSubmersivePresentation.comp (graphAwayLoc f v).toPreSubmersivePresentation
    (graphPreSubmersivePresentation f v hv)

private theorem graphAwayPre_jacobian_isUnit [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    IsUnit (graphAwayPre f v hv).jacobian := by
  rw [graphAwayPre,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (isUnit_algebraMap_jacobian f v hv).mul (graphAwayLoc f v).jacobian_isUnit

private def graphAwaySub [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    Algebra.SubmersivePresentation (MvPolynomial τ R) (GraphAway f v)
      (Unit ⊕ Fin (Fintype.card σ)) (Unit ⊕ Fin (Fintype.card τ)) :=
  Algebra.SubmersivePresentation.reindex
    { toPreSubmersivePresentation := graphAwayPre f v hv
      jacobian_isUnit := graphAwayPre_jacobian_isUnit f v hv }
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin σ).symm)
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin τ).symm)

theorem isStandardSmooth_graphAway [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    Algebra.IsStandardSmooth (MvPolynomial τ R) (GraphAway f v) := by
  constructor
  exact ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    ⟨graphAwaySub f v hv⟩⟩

theorem isStandardSmoothOfRelativeDimension_graphAway [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    Algebra.IsStandardSmoothOfRelativeDimension n (MvPolynomial τ R) (GraphAway f v) := by
  constructor
  refine ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    graphAwaySub f v hv, ?_⟩
  rw [Nat.card_eq_fintype_card (α := σ), Nat.card_eq_fintype_card (α := τ)] at hn
  have h1 : Nat.card (Unit ⊕ Fin (Fintype.card σ)) = 1 + Fintype.card σ := by
    rw [Nat.card_sum]
    simp
  have h2 : Nat.card (Unit ⊕ Fin (Fintype.card τ)) = 1 + Fintype.card τ := by
    rw [Nat.card_sum]
    simp
  show Nat.card (Unit ⊕ Fin (Fintype.card σ)) - Nat.card (Unit ⊕ Fin (Fintype.card τ)) = n
  rw [h1, h2]
  omega

theorem isStandardSmooth_algebraMap_graphAway [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    RingHom.IsStandardSmooth (algebraMap (MvPolynomial τ R) (GraphAway f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphAway f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (GraphAway f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmooth _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphAway f v)))
  rw [h]
  exact isStandardSmooth_graphAway f v hv

theorem isStandardSmoothOfRelativeDimension_algebraMap_graphAway
    [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap (MvPolynomial τ R) (GraphAway f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphAway f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (GraphAway f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmoothOfRelativeDimension n _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (GraphAway f v)))
  rw [h]
  exact isStandardSmoothOfRelativeDimension_graphAway f v hv n hn

end

end Hironaka
