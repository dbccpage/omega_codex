import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.EulerFactors

noncomputable section

namespace PadicSections
namespace G
namespace EulerProductValuationRing

open PowerSeries HR PowerSeriesDlog

theorem sum_groupRingPowerMap (j : ℕ) (d : UnitsGroupRing₂) :
    groupRingSumHom (groupRingPowerMap j d) = d.coeff.sum (fun x c => (c : Qb) * (x : Qb) ^ j) := by
  classical
  induction d using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)).symm
  | single x c =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp [groupRingSumHom, groupRingPowerMap]

theorem eulerFactorProdValuationRing_dlog_coeff (PP : ValuationSubring Qb) (E : UnitsGroupRing₂)
    (hE : ∀ y ∈ E.coeff.support, (y : Qb) ∈ PP) {f : ℕ} (hf : f ≠ 0) (j : ℕ) :
    ((coeff j (dlog (eulerFactorProdValuationRing PP E f)) : PP) : Qb) =
      if j ≠ 0 ∧ f ∣ j then (f : Qb) * groupRingSumHom (groupRingPowerMap (j / f) E) else 0 := by
  rw [eulerFactorProdValuationRing_dlog PP E hf, sum_groupRingPowerMap]
  unfold Finsupp.sum
  rw [map_sum]
  change PP.subtype (∑ x ∈ E.coeff.support, coeff j (E.coeff x • eulerFactorGeometricSeries (toValuationSubringOrZero PP (x : Qb)) f)) = _
  rw [map_sum]
  simp only [map_zsmul, eulerFactorGeometricSeries, coeff_mk]
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    change E.coeff x • ((f : Qb) * ((toValuationSubringOrZero PP (x : Qb) : PP) : Qb) ^ (j / f)) = _
    rw [coe_toPP_of_mem PP (hE x hx), zsmul_eq_mul]
    ring
  · simp

theorem map_oneSubCMulXPowUnit {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (y : R) (f : ℕ) :
    Units.map (PowerSeries.map g).toMonoidHom (oneSubCMulXPowUnit y f) = oneSubCMulXPowUnit (g y) f := by
  ext1
  by_cases hf : f = 0
  · simp [oneSubCMulXPowUnit, hf]
  · rw [Units.coe_map, oneSubCMulXPowUnit_val _ hf, oneSubCMulXPowUnit_val _ hf]
    simp

theorem oneSubCMulXPowUnit_zero {R : Type} [CommRing R] (f : ℕ) : oneSubCMulXPowUnit (0 : R) f = 1 := by
  ext1
  by_cases hf : f = 0
  · simp [oneSubCMulXPowUnit, hf]
  · rw [oneSubCMulXPowUnit_val _ hf]; simp

theorem eulerFactorProdValuationRing_res (PP : ValuationSubring Qb) (E : UnitsGroupRing₂)
    (hE : ∀ y ∈ E.coeff.support, (y : Qb) ∈ PP) (f : ℕ) :
    Units.map (PowerSeries.map (IsLocalRing.residue PP)).toMonoidHom (eulerFactorProdValuationRing PP E f) =
      eulKf (uMap PP E) f := by
  classical
  unfold eulerFactorProdValuationRing
  rw [map_finsuppProd]
  simp only [map_zpow, map_oneSubCMulXPowUnit]
  unfold uMap Finsupp.sum Finsupp.prod
  rw [eulKf_sum]
  refine Finset.prod_congr rfl fun x hx => ?_
  dsimp only
  split_ifs with h
  · rw [eulKf_single]
    have e1 : toValuationSubringOrZero PP (x : Qb) = ((PP.unitGroupMulEquiv ⟨x, (PP.mem_unitGroup_iff x).2 h⟩ : PPˣ) : PP) :=
      Subtype.ext (by rw [coe_toPP_of_mem PP (hE x hx)]; rfl)
    rw [e1]
    rfl
  · rw [eulKf_zero]
    have hlt : PP.valuation (x : Qb) < 1 :=
      lt_of_le_of_ne ((PP.valuation_le_one_iff _).2 (hE x hx)) h
    have h0 : IsLocalRing.residue PP (toValuationSubringOrZero PP (x : Qb)) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, coe_toPP_of_mem PP (hE x hx)]
      exact hlt
    rw [h0, oneSubCMulXPowUnit_zero, one_zpow]

theorem eulKf_unitGroupRingBracket {K : Type} [Field K] (c : K) {f : ℕ} (hf : f ≠ 0) :
    (eulKf (unitGroupRingBracket c) f : PowerSeries K) * (1 - C c * X ^ f) = 1 := by
  unfold unitGroupRingBracket
  split_ifs with h
  · rw [eulKf_single, ← oneSubCMulXPowUnit_val _ hf, zpow_neg_one]
    simp
  · have h' : c = 0 := not_not.mp h
    subst h'
    simp [eulKf_zero]

theorem euler_eq_eulKf {K : Type} [Field K] (m : MonoidAlgebra ℤ Kˣ) :
    EulerProductSignedSet.euler (Finsupp.mapDomain (fun a : Kˣ => (a : K)) m.coeff) = eulKf m 1 := by
  classical
  unfold EulerProductSignedSet.euler eulKf
  rw [Finsupp.prod_mapDomain_index (fun _ => by simp) (fun _ _ _ => by rw [neg_add, zpow_add])]
  refine Finsupp.prod_congr fun a _ => ?_
  congr 1
  ext1
  rw [oneSubCMulXPowUnit_val _ one_ne_zero, pow_one]
  simp [EulerProductSignedSet.oneSubU]

end EulerProductValuationRing
end G
end PadicSections
