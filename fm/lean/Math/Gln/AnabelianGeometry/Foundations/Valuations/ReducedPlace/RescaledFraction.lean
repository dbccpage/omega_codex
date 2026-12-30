import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.PolynomialReduction
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.MonicRescaling
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.PolynomialCongruence
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.MinpolyCoefficients

noncomputable section

namespace PadicSections
namespace G
namespace NumeratorInMaximalIdeal

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction MonicPolynomialRescaling PolynomialValueCongruence CompositeRingCongruentToConstant Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

abbrev polynomialValueInTower (l : ℕ) (a : Fin n → Option (HE.Cl K)) (P : Polynomial (HE.Cl K)) : MarkedLineTower l a :=
  P.eval₂ (cH l a) (tM l a)

theorem hO (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    ∀ c, cH l a c ∈ W.1 := fun c => W.2.2 c

theorem h1 (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    ∀ c : HE.Cl K, c ≠ 0 → W.1.valuation (cH l a c) = 1 := by
  intro c hc
  have ha := (W.1.valuation_le_one_iff _).2 (hO W c)
  have hb := (W.1.valuation_le_one_iff _).2 (hO W c⁻¹)
  rw [map_inv₀, map_inv₀] at hb
  have h0 : 0 < W.1.valuation (cH l a c) := by
    refine lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 ?_))
    exact (_root_.map_ne_zero _).2 hc
  exact le_antisymm ha ((inv_le_one₀ h0).1 hb)

theorem polynomialValueInTower_ne_zero (P : Polynomial (HE.Cl K)) (hP : P ≠ 0) : polynomialValueInTower l a P ≠ 0 := by
  intro h
  apply hP
  apply inj_sub (l := l) (a := a) 0 P
  have e : tM l a - cM l a 0 = tM l a := by rw [cM, map_zero, map_zero, sub_zero]
  rw [e]; exact h

theorem algebraMap_ratFunc_eq_polyImage_div (e : RatFunc (HE.Cl K)) :
    algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e = polynomialValueInTower l a e.num / polynomialValueInTower l a e.denom := by
  rw [polynomialValueInTower, polynomialValueInTower, poly_eq, poly_eq, ← map_div₀, RatFunc.num_div_denom]

theorem polynomialValueInTower_C_mul (c : HE.Cl K) (P : Polynomial (HE.Cl K)) : polynomialValueInTower l a (C c * P) = cH l a c * polynomialValueInTower l a P := by
  rw [polynomialValueInTower, polynomialValueInTower, eval₂_mul, eval₂_C]

theorem pole (e : RatFunc (HE.Cl K)) (r : HE.Cl K) (hr : e.denom.IsRoot r)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (some r) W) : 1 < W.1.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) := by
  rw [algebraMap_ratFunc_eq_polyImage_div]
  have ht := over_some hW
  have hN : e.num.eval r ≠ 0 := by
    obtain ⟨p, q, hpq⟩ := RatFunc.isCoprime_num_denom e
    intro h0
    have := congrArg (Polynomial.eval r) hpq
    rw [eval_add, eval_mul, eval_mul, h0, hr.eq_zero, eval_one] at this
    simp at this
  refine one_lt_div (h1 W) hN (eval_cong W.1 (cH l a) (hO W) _ r ht e.num) ?_ (polynomialValueInTower_ne_zero _ (RatFunc.denom_ne_zero e))
  have := eval_cong W.1 (cH l a) (hO W) _ r ht e.denom
  rwa [hr.eq_zero, map_zero, sub_zero] at this

end NumeratorInMaximalIdeal
end G
end PadicSections

namespace PadicSections
namespace G
namespace NumeratorInMaximalIdeal

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction MonicPolynomialRescaling PolynomialValueCongruence CompositeRingCongruentToConstant Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem w_lt_of (D : Dat l a u) (x : MarkedLineTower l a) (hx : x ∈ D.w) (h : D.j (IsLocalRing.residue D.w ⟨x, hx⟩) = 0) :
    D.w.valuation x < 1 := by
  have h0 : IsLocalRing.residue D.w ⟨x, hx⟩ = 0 := by
    by_contra hne
    rw [← ne_eq, IsLocalRing.residue_ne_zero_iff_isUnit] at hne
    obtain ⟨v, hv⟩ := hne
    have : D.j (IsLocalRing.residue D.w ((v : D.w) * ((v⁻¹ : D.wˣ) : D.w))) = 1 := by
      rw [Units.mul_inv, map_one, map_one]
    rw [map_mul, map_mul, hv, h, zero_mul] at this
    exact zero_ne_one this
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
  exact h0

theorem j_zero_of (D : Dat l a u) (x : MarkedLineTower l a) (hx : x ∈ D.w) (h : D.w.valuation x < 1) :
    D.j (IsLocalRing.residue D.w ⟨x, hx⟩) = 0 := by
  have : IsLocalRing.residue D.w ⟨x, hx⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; exact h
  rw [this, map_zero]

theorem split (D : Dat l a u) (e : RatFunc (HE.Cl K))
    (he : D.w.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) < 1) :
    ∃ Pu : Polynomial u,
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e =
        polynomialValueInTower l a (Pu.map u.subtype) / polynomialValueInTower l a (((e.denom.roots.map (fct u)).prod).map u.subtype) ∧
      polynomialValueInTower l a (((e.denom.roots.map (fct u)).prod).map u.subtype) ≠ 0 ∧
      Pu.map (IsLocalRing.residue u) = 0 ∧
      e.denom = C (e.denom.roots.map (rootScalar u)).prod * ((e.denom.roots.map (fct u)).prod).map u.subtype := by
  set R := e.denom.roots
  set Qu := (R.map (fct u)).prod
  set μ := (R.map (rootScalar u)).prod
  have hμ : μ ≠ 0 := prod_rootScalar_ne_zero u R
  have hD : e.denom = C μ * Qu.map u.subtype := by
    rw [← prod_eq u R]
    exact (IsAlgClosed.splits e.denom).eq_prod_roots_of_monic (RatFunc.monic_denom e)
  have hQ0 : Qu.map u.subtype ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD; exact RatFunc.denom_ne_zero e hD
  have hQne : polynomialValueInTower l a (Qu.map u.subtype) ≠ 0 := polynomialValueInTower_ne_zero _ hQ0
  have hmon : (Qu.map (IsLocalRing.residue u)).Monic := prod_res_monic u R
  clear_value R Qu μ
  obtain ⟨P', hP'⟩ : ∃ P', P' = C μ⁻¹ * e.num := ⟨_, rfl⟩
  have hN : e.num = C μ * P' := by
    rw [hP', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hμ, C_1, one_mul]
  have hφμ : cH l a μ ≠ 0 := (_root_.map_ne_zero _).2 hμ
  have hE : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e = polynomialValueInTower l a P' / polynomialValueInTower l a (Qu.map u.subtype) := by
    rw [algebraMap_ratFunc_eq_polyImage_div, hN, hD, polynomialValueInTower_C_mul, polynomialValueInTower_C_mul]
    exact mul_div_mul_left _ _ hφμ
  have hQw : polynomialValueInTower l a (Qu.map u.subtype) ∈ D.w := by have := (ev D Qu).2; rw [ev_coe] at this; exact this
  have hQj : D.j (IsLocalRing.residue D.w ⟨_, hQw⟩) ≠ 0 := by
    have := ev_j_ne D Qu hmon.ne_zero
    convert this using 3
    exact Subtype.ext (ev_coe D Qu).symm
  have hP'v : D.w.valuation (polynomialValueInTower l a P') < 1 := by
    have e1 : polynomialValueInTower l a P' = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e * polynomialValueInTower l a (Qu.map u.subtype) := by
      rw [hE, div_mul_cancel₀ _ hQne]
    rw [e1, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((D.w.valuation_le_one_iff _).2 hQw)) he
  have hP'w : polynomialValueInTower l a P' ∈ D.w := (D.w.valuation_le_one_iff _).1 hP'v.le
  have hcoef := (poly_mem_iff D P').1 hP'w
  obtain ⟨Pu, hPu⟩ : ∃ Pu : Polynomial u, Pu.map u.subtype = P' := by
    have : P' ∈ Polynomial.lifts u.subtype :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun m => ⟨⟨_, hcoef m⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).1 this
    exact ⟨q, hq⟩
  refine ⟨Pu, by rw [hPu]; exact hE, hQne, ?_, hD⟩
  by_contra hne
  apply ev_j_ne D Pu hne
  have hv : D.w.valuation ((ev D Pu : D.w) : MarkedLineTower l a) < 1 := by rw [ev_coe, hPu]; exact hP'v
  have := j_zero_of D _ (ev D Pu).2 hv
  exact this

end NumeratorInMaximalIdeal
end G
end PadicSections
