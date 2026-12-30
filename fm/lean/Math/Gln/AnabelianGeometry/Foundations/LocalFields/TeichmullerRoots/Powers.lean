import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.FibreStatements

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerMapPowers

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT Classical

theorem teichmullerMap_pow_succ {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p)
    (x : AlgebraicClosure k) (n : ℕ) : om.om (x ^ (n + 1)) = om.om x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, om.mul, ih, ← pow_succ]

theorem mu0_holds : PadicSections.G.GeoOfTrT.TruncatedWittTeichmullerFacts := by
  intro p _ k _ _ _ om q hq κ Fs h0
  refine ⟨?_, ?_⟩
  · have e : ((p : ℕ) : WittLevelRing om q κ) = Ideal.Quotient.mk _ ((p : ℕ) : ConstructionWittRing om q) := (map_natCast _ p).symm
    rw [e, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ha
    have hne : a0 ≠ 0 := fun h => h0 (h ▸ ha0)
    set x := algebraMap k (AlgebraicClosure k) a0 with hx
    have hxq : x ^ q = x := by haveI := Fintype.ofFinite k; rw [hx, ← map_pow, hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hmem : om.om x ∈ TeichmullerWittSubring k om q := Subring.subset_closure (Or.inr ⟨x, hxq, rfl⟩)
    have htk : tk om q a0 = ⟨om.om x, hmem⟩ := by
      unfold tk; rw [dif_pos hmem]
    have hq1 : 1 ≤ q := by rw [hq]; exact Nat.card_pos
    have hx0 : x ≠ 0 := (_root_.map_ne_zero _).mpr hne
    obtain ⟨n, hn1, hn⟩ := om.root x hx0
    have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : Nat.Prime p).one_lt
    have hu : IsUnit (⟨om.om x, hmem⟩ : ConstructionWittRing om q) := by
      have hab : (⟨om.om x, hmem⟩ : ConstructionWittRing om q) * ⟨om.om x ^ (p ^ n - 1 - 1), pow_mem hmem _⟩ = 1 := by
        apply Subtype.ext
        show om.om x * om.om x ^ (p ^ n - 1 - 1) = 1
        rw [← pow_succ', Nat.sub_add_cancel (by omega), hn]
      exact ⟨⟨_, _, hab, (mul_comm _ _).trans hab⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [htk, ← map_pow]
      congr 1
      apply Subtype.ext
      show om.om x ^ q = om.om x
      have h := teichmullerMap_pow_succ om x (q - 1)
      rw [Nat.sub_add_cancel hq1] at h
      rw [← h, hxq]
    · rw [htk]; exact hu.map _

end TeichmullerMapPowers
end G
end PadicSections
