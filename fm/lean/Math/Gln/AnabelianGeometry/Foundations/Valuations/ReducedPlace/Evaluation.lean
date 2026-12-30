import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.EvaluationInfinite

noncomputable section

namespace PadicSections
namespace G
namespace RationalFunctionValueReduction

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction MonicPolynomialRescaling PolynomialValueCongruence CompositeRingCongruentToConstant
  NumeratorInMaximalIdeal FiniteReductionEvaluation InfiniteReductionEvaluation Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem ev_inf (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hab : abar u a i = none) (s0 : HE.Cl K) (hs0 : u.valuation s0 < 1)
    (hs : W.1.valuation ((tM l a)⁻¹ - cH l a s0) < 1) (e : RatFunc (HE.Cl K))
    (he : D.w.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) < 1)
    (hPl : ∀ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
      (be : Option (HE.Cl K)), Over l a be W' → redPt u be = abar u a i →
      IsCongruentToIntegralConstant W'.1 (cH l a) u (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e)) :
    congruentToMaximalConstant W.1 (cH l a) u (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) := by
  obtain ⟨Pu, hE, hQne, hPolynomialPresentation, hD⟩ := split D e he
  set R := e.denom.roots
  set Qu := (R.map (fct u)).prod
  have hRu : ∀ r ∈ R, r ∈ u := by
    intro r hr
    by_contra h
    apply root_red e i hPl r hr
    rw [hab]; simp only [redPt, dif_neg h]
  rw [prod_of_mem u R hRu, C_1, one_mul] at hD
  clear_value Qu R
  have hlc : (Qu.map u.subtype).coeff (Qu.map u.subtype).natDegree = 1 := by
    have := (RatFunc.monic_denom e).leadingCoeff
    rw [hD] at this; exact this
  have hQ1 : (Qu.map (IsLocalRing.residue u)).coeff (Qu.map u.subtype).natDegree = 1 := by
    rw [coeff_map]
    have h2 : (Qu.coeff (Qu.map u.subtype).natDegree : HE.Cl K) = 1 := by
      rw [← hlc, coeff_map]; rfl
    have h3 : Qu.coeff (Qu.map u.subtype).natDegree = 1 := Subtype.ext h2
    rw [h3, map_one]
  obtain ⟨W2, hW2⟩ := exists_over (l := l) (a := a) none
  have hle := mem_O (hO W2) (hPl W2 none hW2 (by rw [hab]; rfl))
  rw [hE] at hle
  have hPd := deg_le _ _ hQne W2 hW2 hle
  rw [hE]
  exact inf_val W Pu Qu _ hPd le_rfl hQ1 hPolynomialPresentation s0 hs0 hs

theorem ev_main (D : Dat l a u) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW : Over l a (a i) W) (e : RatFunc (HE.Cl K))
    (he : D.w.valuation (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) < 1)
    (hPl : ∀ (W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
      (be : Option (HE.Cl K)), Over l a be W' → redPt u be = abar u a i →
      IsCongruentToIntegralConstant W'.1 (cH l a) u (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e)) :
    congruentToMaximalConstant W.1 (cH l a) u (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) e) := by
  cases hai : a i with
  | none =>
    have hab : abar u a i = none := by simp only [abar, hai, redPt]
    rw [hai] at hW
    have ht := over_none hW
    have h0t : 0 < W.1.valuation (tM l a) :=
      lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 tM_ne_zero))
    refine ev_inf D i W hab 0 (by rw [Valuation.map_zero]; exact zero_lt_one) ?_ e he hPl
    rw [map_zero, sub_zero, map_inv₀]; exact (inv_lt_one₀ h0t).2 ht
  | some c =>
    by_cases hc : c ∈ u
    · exact ev_fin D i W c hc hai hW e he hPl
    · have hab : abar u a i = none := by simp only [abar, hai, redPt, dif_neg hc]
      rw [hai] at hW
      have hc0 : c ≠ 0 := fun h0 => hc (h0 ▸ u.zero_mem)
      refine ev_inf D i W hab c⁻¹ ?_ (inv_cong (h1 W) hc0 (over_some hW)) e he hPl
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.inv_mem_nonunits_iff]
      exact Or.inr hc

end RationalFunctionValueReduction
end G
end PadicSections
