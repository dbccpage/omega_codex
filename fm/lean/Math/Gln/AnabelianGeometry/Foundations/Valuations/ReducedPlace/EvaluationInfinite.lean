import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.EvaluationFinite

noncomputable section

namespace PadicSections
namespace G
namespace InfiniteReductionEvaluation

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction MonicPolynomialRescaling PolynomialValueCongruence CompositeRingCongruentToConstant
  NumeratorInMaximalIdeal FiniteReductionEvaluation Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem reflect_map' {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (P : Polynomial R) :
    (reflect N P).map f = reflect N (P.map f) := by
  ext m; simp [coeff_reflect, coeff_map]

theorem pim_eq_eval_reflect_mul_pow (P : Polynomial (HE.Cl K)) (N : ℕ) (hP : P.natDegree ≤ N) :
    polynomialValueInTower l a P = (reflect N P).eval₂ (cH l a) (tM l a)⁻¹ * (tM l a) ^ N := by
  let _ : Invertible (tM l a) := invertibleOfNonzero tM_ne_zero
  have := eval₂_reflect_mul_pow (cH l a) (tM l a) N P hP
  rw [invOf_eq_inv] at this
  exact this.symm

theorem div_reflect (P Q : Polynomial (HE.Cl K)) (N : ℕ) (hP : P.natDegree ≤ N) (hQ : Q.natDegree ≤ N) :
    polynomialValueInTower l a P / polynomialValueInTower l a Q =
      (reflect N P).eval₂ (cH l a) (tM l a)⁻¹ / (reflect N Q).eval₂ (cH l a) (tM l a)⁻¹ := by
  rw [pim_eq_eval_reflect_mul_pow P N hP, pim_eq_eval_reflect_mul_pow Q N hQ]
  exact mul_div_mul_right _ _ (pow_ne_zero _ tM_ne_zero)

theorem deg_le (P Q : Polynomial (HE.Cl K)) (hQ : polynomialValueInTower l a Q ≠ 0)
    (W2 : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (hW2 : Over l a none W2) (hle : W2.1.valuation (polynomialValueInTower l a P / polynomialValueInTower l a Q) ≤ 1) :
    P.natDegree ≤ Q.natDegree := by
  by_contra hlt
  push Not at hlt
  have ht := over_none hW2
  have h0t : 0 < W2.1.valuation (tM l a) :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 tM_ne_zero))
  have hsv : W2.1.valuation ((tM l a)⁻¹ - cH l a 0) < 1 := by
    rw [map_zero, sub_zero, map_inv₀]; exact (inv_lt_one₀ h0t).2 ht
  have hPne : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hlt; omega
  have hN := eval_cong W2.1 (cH l a) (hO W2) _ 0 hsv (reflect P.natDegree P)
  have hDn := eval_cong W2.1 (cH l a) (hO W2) _ 0 hsv (reflect P.natDegree Q)
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at hN hDn
  rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero, sub_zero] at hDn
  have hlc : P.coeff P.natDegree ≠ 0 := by have := leadingCoeff_ne_zero.2 hPne; exact this
  have hRD0 : (reflect P.natDegree Q).eval₂ (cH l a) (tM l a)⁻¹ ≠ 0 := by
    intro h0
    apply hQ
    rw [pim_eq_eval_reflect_mul_pow Q P.natDegree hlt.le, h0, zero_mul]
  have hgt := one_lt_div (h1 W2) hlc hN hDn hRD0
  rw [div_reflect P Q P.natDegree le_rfl hlt.le] at hle
  exact absurd hle (not_le.2 hgt)

end InfiniteReductionEvaluation
end G
end PadicSections

namespace PadicSections
namespace G
namespace InfiniteReductionEvaluation

open B GenusZeroSpecialisation HR SpecialisationDatum TowerPlacesOverLinePoints IntegralPolynomialReduction MonicPolynomialRescaling PolynomialValueCongruence CompositeRingCongruentToConstant
  NumeratorInMaximalIdeal FiniteReductionEvaluation Polynomial

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem inf_val (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (Pu Qu : Polynomial u) (d : ℕ) (hPd : (Pu.map u.subtype).natDegree ≤ d)
    (hQd : (Qu.map u.subtype).natDegree ≤ d) (hQ1 : (Qu.map (IsLocalRing.residue u)).coeff d = 1)
    (hPolynomialPresentation : Pu.map (IsLocalRing.residue u) = 0) (s0 : HE.Cl K) (hs0 : u.valuation s0 < 1)
    (hs : W.1.valuation ((tM l a)⁻¹ - cH l a s0) < 1) :
    congruentToMaximalConstant W.1 (cH l a) u (polynomialValueInTower l a (Pu.map u.subtype) / polynomialValueInTower l a (Qu.map u.subtype)) := by
  have hs0m : s0 ∈ u := (u.valuation_le_one_iff _).1 hs0.le
  have hres0 : IsLocalRing.residue u ⟨s0, hs0m⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; exact hs0
  have hRP : reflect d (Pu.map u.subtype) = (reflect d Pu).map u.subtype := (reflect_map' _ _ _).symm
  have hRQ : reflect d (Qu.map u.subtype) = (reflect d Qu).map u.subtype := (reflect_map' _ _ _).symm
  have hRN := eval_cong W.1 (cH l a) (hO W) _ s0 hs ((reflect d Pu).map u.subtype)
  rw [show s0 = ((⟨s0, hs0m⟩ : u) : HE.Cl K) from rfl, FiniteReductionEvaluation.eval_sub] at hRN
  have hRNv : u.valuation (((reflect d Pu).eval ⟨s0, hs0m⟩ : u) : HE.Cl K) < 1 := by
    apply val_lt_of; rw [res_eval, reflect_map', hPolynomialPresentation, reflect_zero, eval_zero]
  have hRD := eval_cong W.1 (cH l a) (hO W) _ s0 hs ((reflect d Qu).map u.subtype)
  rw [show s0 = ((⟨s0, hs0m⟩ : u) : HE.Cl K) from rfl, FiniteReductionEvaluation.eval_sub] at hRD
  have hRDv : u.valuation (((reflect d Qu).eval ⟨s0, hs0m⟩ : u) : HE.Cl K) = 1 := by
    apply val_one_of
    rw [res_eval, reflect_map', hres0, ← coeff_zero_eq_eval_zero, coeff_reflect,
      revAt_le (Nat.zero_le _), Nat.sub_zero, hQ1]
    exact one_ne_zero
  rw [div_reflect _ _ d hPd hQd, hRP, hRQ, div_eq_inv_mul]
  exact congruentToMaximalConstant_mul (hO W) (wu_inv_of_congruent_unit (h1 W) hRDv hRD) ⟨_, hRNv, hRN⟩

end InfiniteReductionEvaluation
end G
end PadicSections
