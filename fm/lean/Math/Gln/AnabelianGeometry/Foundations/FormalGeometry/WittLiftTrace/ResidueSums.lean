import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.RepeatedWords

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrG4

open KummerReductionSourceData Classical

variable {p : ℕ} [Fact p.Prime]

theorem resid_pow {K : Type} [Field K] (v : ValuationSubring K) (b : K) (hb : b ∈ v) (c : ℕ) :
    resid v (b ^ c) = resid v b ^ c := by
  unfold resid
  have hbc : b ^ c ∈ v := pow_mem hb c
  rw [dif_pos hb, dif_pos hbc]
  rw [← map_pow]
  rfl

theorem prod_mem_v {K : Type} [Field K] {I : Type} [Fintype I] (v : ValuationSubring K) (h : I → K)
    (hv : ∀ i, v.valuation (h i) = 1) (e : I → ℕ) : (∏ i, h i ^ e i) ∈ v := by
  refine prod_mem fun i _ => pow_mem ?_ _
  rw [← ValuationSubring.valuation_le_one_iff]
  exact (hv i).le

theorem teichmuller_residueSum_eq {k K : Type} [Field k] [Field K] [Algebra k K] (om : TeichmullerMapData k p)
    (S : Set (ValuationSubring K)) {I : Type} [Fintype I] {q : ℕ} (h : I → K)
    (hh : ∀ i, ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation (h i) = 1)
    (u : List (I → Fin q)) (m : ℕ) (hq2 : 2 ≤ q ^ u.length) :
    sm (K := K) k om S (q ^ u.length) m (∏ i, h i ^ ModelConstruction.xw u i) =
      ∑ᶠ x ∈ Pts (K := K) k S (q ^ ((List.replicate m u).flatten).length),
        om.om (x.2 (resid x.1 (∏ i, h i ^ ModelConstruction.xw (List.replicate m u).flatten i))) := by
  unfold sm
  have e : q ^ ((List.replicate m u).flatten).length = (q ^ u.length) ^ m := by
    rw [GeoOfTrG3.len_rep, mul_comm, pow_mul]
  rw [e]
  refine finsum_mem_congr rfl fun x hx => ?_
  have hv : ∀ i, x.1.valuation (h i) = 1 := fun i => hh i x.1 hx.1 hx.2.1
  have hc : ((q ^ u.length) ^ m - 1) / (q ^ u.length - 1) = ∑ j ∈ Finset.range m, (q ^ u.length) ^ j :=
    (Nat.geomSum_eq hq2 m).symm
  have hB : (∏ i, h i ^ ModelConstruction.xw (List.replicate m u).flatten i) =
      (∏ i, h i ^ ModelConstruction.xw u i) ^ (∑ j ∈ Finset.range m, (q ^ u.length) ^ j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [GeoOfTrG3.xw_replicate_flatten, ← pow_mul, mul_comm]
  rw [hc, hB, resid_pow _ _ (prod_mem_v x.1 h hv _), map_pow]

end GeoOfTrG4
end G
end PadicSections
