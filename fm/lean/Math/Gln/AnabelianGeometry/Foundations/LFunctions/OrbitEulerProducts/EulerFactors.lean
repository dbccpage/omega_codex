import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.LogarithmicDerivativeUniqueness

noncomputable section

namespace PadicSections
namespace G
namespace EulerProductValuationRing

open PowerSeries HR PowerSeriesDlog

def toValuationSubringOrZero (PP : ValuationSubring Qb) (y : Qb) : PP :=
  open Classical in if h : y ∈ PP then ⟨y, h⟩ else 0

theorem coe_toPP_of_mem (PP : ValuationSubring Qb) {y : Qb} (h : y ∈ PP) : ((toValuationSubringOrZero PP y : PP) : Qb) = y := by
  simp [toValuationSubringOrZero, h]

def eulerFactorProdValuationRing (PP : ValuationSubring Qb) (E : UnitsGroupRing₂) (f : ℕ) : (PowerSeries PP)ˣ :=
  E.coeff.prod fun x m => (oneSubCMulXPowUnit (toValuationSubringOrZero PP (x : Qb)) f) ^ (-m)

def eulKf {K : Type} [CommRing K] (E : MonoidAlgebra ℤ Kˣ) (f : ℕ) : (PowerSeries K)ˣ :=
  E.coeff.prod fun a m => (oneSubCMulXPowUnit (a : K) f) ^ (-m)

theorem eulerFactorProdValuationRing_dlog (PP : ValuationSubring Qb) (E : UnitsGroupRing₂) {f : ℕ} (hf : f ≠ 0) :
    dlog (eulerFactorProdValuationRing PP E f) = E.coeff.sum fun x m => m • eulerFactorGeometricSeries (toValuationSubringOrZero PP (x : Qb)) f := by
  unfold eulerFactorProdValuationRing Finsupp.prod Finsupp.sum
  rw [dlog_prod]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dlog_zpow]
  have h := dlog_inv (oneSubCMulXPowUnit (toValuationSubringOrZero PP (x : Qb)) f)⁻¹
  rw [inv_inv, dlog_inv_oneSubCMulXPowUnit _ hf] at h
  rw [h, smul_neg, neg_smul, neg_neg]

theorem eulerFactorProdValuationRing_add (PP : ValuationSubring Qb) (E1 E2 : UnitsGroupRing₂) (f : ℕ) :
    eulerFactorProdValuationRing PP (E1 + E2) f = eulerFactorProdValuationRing PP E1 f * eulerFactorProdValuationRing PP E2 f := by
  classical
  unfold eulerFactorProdValuationRing
  rw [MonoidAlgebra.coeff_add, Finsupp.prod_add_index' (fun _ => by simp)
    (fun _ m1 m2 => by rw [neg_add, zpow_add])]

theorem eulKf_add {K : Type} [CommRing K] (E1 E2 : MonoidAlgebra ℤ Kˣ) (f : ℕ) :
    eulKf (E1 + E2) f = eulKf E1 f * eulKf E2 f := by
  classical
  unfold eulKf
  rw [MonoidAlgebra.coeff_add, Finsupp.prod_add_index' (fun _ => by simp)
    (fun _ m1 m2 => by rw [neg_add, zpow_add])]

theorem eulKf_zero {K : Type} [CommRing K] (f : ℕ) : eulKf (0 : MonoidAlgebra ℤ Kˣ) f = 1 := by
  simp [eulKf]

theorem eulKf_single {K : Type} [CommRing K] (a : Kˣ) (m : ℤ) (f : ℕ) :
    eulKf (MonoidAlgebra.single a m) f = (oneSubCMulXPowUnit (a : K) f) ^ (-m) := by
  unfold eulKf
  rw [MonoidAlgebra.coeff_single, Finsupp.prod_single_index (by simp)]

theorem eulKf_sum {K ι : Type} [CommRing K] (s : Finset ι) (g : ι → MonoidAlgebra ℤ Kˣ) (f : ℕ) :
    eulKf (∑ i ∈ s, g i) f = ∏ i ∈ s, eulKf (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eulKf_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eulKf_add, ih]

end EulerProductValuationRing
end G
end PadicSections
