import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.ValuationOrder
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Part02

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel B

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k)
  (ht : Idx X.J X.t → Kt) (hL : IsFunField X.k Kt)

theorem functionMonomial_ne_zero (hnz : ∀ i, ht i ≠ 0) (x : Idx X.J X.t → ℕ) : hpt X Kt ht x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hnz i)

theorem dvd_sum_placeOrder_of_valuation_eq_one (hnz : ∀ i, ht i ≠ 0) (v : ValuationSubring Kt) (hv : v ≠ ⊤)
    (x0 : Idx X.J X.t → ℕ) (N : ℕ) (hN : 1 ≤ N) (u : Kt)
    (h : v.valuation (hpt X Kt ht x0 ^ (qq X - 1) / u ^ N) = 1) :
    (N : ℤ) ∣ ∑ i, (((qq X : ℤ) - 1) * OrderAtValuationSubring hL v (ht i)) * (x0 i : ℤ) := by
  by_cases hu : u = 0
  · rw [hu, zero_pow (by omega), div_zero, map_zero] at h
    exact absurd h zero_ne_one
  have hA := pow_ne_zero (qq X - 1) (functionMonomial_ne_zero X Kt ht hnz x0)
  have hB := pow_ne_zero N hu
  have hvB : v.valuation (u ^ N) ≠ 0 := by simpa using hB
  rw [map_div₀, div_eq_one_iff_eq hvB] at h
  have e := valuation_placeUniformizer_zpow_inj hL v hv _ _
    ((orderAtValuationSubring_spec hL v hv _ hA).symm.trans (h.trans (orderAtValuationSubring_spec hL v hv _ hB)))
  rw [orderAtValuationSubring_pow hL v hv _ (functionMonomial_ne_zero X Kt ht hnz x0), orderAtValuationSubring_pow hL v hv _ hu,
    hpt, orderAtValuationSubring_prod hL v hv _ hnz] at e
  have hq1 : ((qq X - 1 : ℕ) : ℤ) = (qq X : ℤ) - 1 := by
    have : 1 ≤ qq X := NeZero.pos (qq X)
    push_cast [this]; ring
  refine ⟨OrderAtValuationSubring hL v u, ?_⟩
  rw [← e, hq1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem dvd_sum_placeOrder_mul_of_div_eq_pow (hnz : ∀ i, ht i ≠ 0) (v : ValuationSubring Kt) (hv : v ≠ ⊤)
    (de : Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) (x0 : Idx X.J X.t → ℕ) (N : ℕ) (hN : 1 ≤ N) (z : Kt)
    (h : de (hpt X Kt ht x0) / hpt X Kt ht x0 = z ^ N) :
    (N : ℤ) ∣ ∑ i, OrderAtValuationSubring hL v (de (ht i) / ht i) * (x0 i : ℤ) := by
  have hr : ∀ i, de (ht i) / ht i ≠ 0 := fun i =>
    div_ne_zero (fun h0 => hnz i (de.injective (h0.trans (map_zero de).symm))) (hnz i)
  have e1 : de (hpt X Kt ht x0) / hpt X Kt ht x0 = ∏ i, (de (ht i) / ht i) ^ x0 i := by
    unfold hpt
    rw [map_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, div_pow]
  rw [e1] at h
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow (by omega)] at h
    exact (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hr i)) h
  have e := congrArg (OrderAtValuationSubring hL v) h
  rw [orderAtValuationSubring_prod hL v hv _ hr, orderAtValuationSubring_pow hL v hv _ hz] at e
  refine ⟨OrderAtValuationSubring hL v z, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end

end Hzk
end G
end PadicSections
