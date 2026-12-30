import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.WittVectorIntegrality

noncomputable section

namespace PadicSections
namespace G
namespace RedFiltA

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem teichmullerMap_one₅ (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  have h1 : om.om 1 = om.om 1 * om.om 1 := by rw [← om.mul, one_mul]
  have h0 : om.om 1 ≠ 0 := by
    intro h
    obtain ⟨n, hn, hr⟩ := om.root 1 one_ne_zero
    have hp : 1 ≤ p ^ n - 1 := by
      have h2 := (Fact.out : p.Prime).two_le
      have : 2 ≤ p ^ n := le_trans h2 (Nat.le_self_pow (by omega) p)
      omega
    rw [h, zero_pow (by omega)] at hr
    exact zero_ne_one hr
  exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)

theorem teichmullerLift_one₃ (om : TeichmullerMapData k p) (q : ℕ) : tk om q (1 : k) = 1 := by
  have h1 : om.om (algebraMap k (AlgebraicClosure k) 1) = 1 := by
    rw [map_one]; exact teichmullerMap_one₅ om
  have h : om.om (algebraMap k (AlgebraicClosure k) 1) ∈ TeichmullerWittSubring k om q := by
    rw [h1]; exact Subring.one_mem _
  unfold tk
  rw [dif_pos h]
  exact Subtype.ext h1

theorem coe_teichmullerLift₂ [Finite k] (om : TeichmullerMapData k p) (q : ℕ) (hq : q = Nat.card k) (a : k) :
    ((tk om q a : ConstructionWittRing om q) : PadicAlgCl p) = om.om (algebraMap k (AlgebraicClosure k) a) := by
  have h : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om q := by
    apply Subring.subset_closure
    right
    refine ⟨algebraMap k (AlgebraicClosure k) a, ?_, rfl⟩
    haveI : Fintype k := Fintype.ofFinite _
    show _ = _
    rw [← map_pow, hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  unfold tk
  rw [dif_pos h]

theorem normp : ‖(p : PadicAlgCl p)‖ < 1 := by
  have : ((p : ℚ_[p]) : PadicAlgCl p) = (p : PadicAlgCl p) := map_natCast _ _
  rw [← this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem eq_of_mk_teichmullerLift_eq [Finite k] (om : TeichmullerMapData k p) (q : ℕ) (hq : q = Nat.card k) (κ : ℕ)
    (hκ : 1 ≤ κ) (a b : k)
    (h : Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ κ}) (tk om q a) =
      Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ κ}) (tk om q b)) : a = b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨w, hw⟩ := h
  have hw' := congrArg (fun x : ConstructionWittRing om q => (x : PadicAlgCl p)) hw
  push_cast at hw'
  rw [coe_teichmullerLift₂ om q hq, coe_teichmullerLift₂ om q hq] at hw'
  have hn : ‖om.om (algebraMap k (AlgebraicClosure k) a) - om.om (algebraMap k (AlgebraicClosure k) b)‖ < 1 := by
    rw [← hw', norm_mul, norm_pow]
    have h1 : ‖(w : PadicAlgCl p)‖ ≤ 1 := WittIntegralReciprocalRoots.wittVectorsIntegral_holds p k om q _ w.2
    have h3 : ‖(p : PadicAlgCl p)‖ ^ κ < 1 := pow_lt_one₀ (norm_nonneg _) normp (by omega)
    calc ‖(w : PadicAlgCl p)‖ * ‖(p : PadicAlgCl p)‖ ^ κ ≤ 1 * ‖(p : PadicAlgCl p)‖ ^ κ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < 1 := by rwa [one_mul]
  exact (algebraMap k (AlgebraicClosure k)).injective (om.sep _ _ hn)

end RedFiltA
end G
end PadicSections
