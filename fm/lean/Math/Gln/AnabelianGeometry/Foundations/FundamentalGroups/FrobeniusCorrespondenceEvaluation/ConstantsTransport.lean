import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.CorrespondenceStatement

noncomputable section

namespace PadicSections
namespace G

variable {p : ℕ} [Fact p.Prime]

theorem charP_ratFuncZModClosure : CharP (HE.RatFuncZModClosure p) p :=
  HE.charP_algClosure_of_algebra (K := RatFunc (ZMod p)) (ka := ZMod p) p

theorem zero_mem_kSet {K : Type} [Field K] : (0 : HE.Cl K) ∈ HE.kSet (K := K) p :=
  ⟨1, le_refl 1, by rw [pow_one, zero_pow (Fact.out : p.Prime).ne_zero]⟩

theorem one_mem_constantsSet_closure {K : Type} [Field K] : (1 : HE.Cl K) ∈ HE.kSet (K := K) p :=
  ⟨1, le_refl 1, one_pow _⟩

theorem inv_mem_kSet₂ {K : Type} [Field K] {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) :
    x⁻¹ ∈ HE.kSet (K := K) p := by
  obtain ⟨N, hN, h⟩ := hx
  exact ⟨N, hN, by rw [inv_pow, h]⟩

theorem kSet_closed_under_ring_operations {x y : HE.RatFuncZModClosure p} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (hy : y ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    x + y ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧ x * y ∈ HE.kSet (K := RatFunc (ZMod p)) p ∧
      x / y ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  haveI := charP_ratFuncZModClosure (p := p)
  have h := HE.constants_closed_add_mul p hx hy
  refine ⟨h.1, h.2.1, ?_⟩
  rw [div_eq_mul_inv]
  exact (HE.constants_closed_add_mul p hx (inv_mem_kSet₂ hy)).2.1

theorem pow_mem_kSet {x : HE.RatFuncZModClosure p} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) (d : ℕ) :
    x ^ d ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  induction d with
  | zero => rw [pow_zero]; exact one_mem_constantsSet_closure
  | succ d ih => rw [pow_succ]; exact (kSet_closed_under_ring_operations ih hx).2.1

section J

variable {K : Type} [Field K] (j : HE.RatFuncZModClosure p → HE.Cl K)
  (hjb : Set.BijOn j (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K) p))
  (hj : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ y ∈ HE.kSet (K := RatFunc (ZMod p)) p,
    j (x + y) = j x + j y ∧ j (x * y) = j x * j y)

include hj in
theorem constantsTransport_map_zero : j 0 = 0 := by
  have h := (hj 0 zero_mem_kSet 0 zero_mem_kSet).1
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include hjb hj in
theorem constantsTransport_map_one : j 1 = 1 := by
  obtain ⟨y, hy, hy1⟩ := hjb.surjOn (one_mem_constantsSet_closure (K := K))
  have h := (hj 1 one_mem_constantsSet_closure y hy).2
  rw [one_mul, hy1, mul_one] at h
  exact h.symm

include hjb hj in
theorem constantsTransport_map_pow {x : HE.RatFuncZModClosure p} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) (d : ℕ) :
    j (x ^ d) = j x ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero]; exact constantsTransport_map_one j hjb hj
  | succ d ih => rw [pow_succ, (hj _ (pow_mem_kSet hx d) _ hx).2, ih, pow_succ]

include hjb hj in
theorem constantsTransport_map_ne_zero {y : HE.RatFuncZModClosure p} (hy : y ∈ HE.kSet (K := RatFunc (ZMod p)) p) (h0 : y ≠ 0) :
    j y ≠ 0 := by
  intro h
  apply h0
  exact hjb.injOn hy zero_mem_kSet (h.trans (constantsTransport_map_zero j hj).symm)

include hjb hj in
theorem constantsTransport_map_div {x y : HE.RatFuncZModClosure p} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (hy : y ∈ HE.kSet (K := RatFunc (ZMod p)) p) : j (x / y) = j x / j y := by
  by_cases h0 : y = 0
  · rw [h0, div_zero, constantsTransport_map_zero j hj, div_zero]
  · have hq := (kSet_closed_under_ring_operations hx hy).2.2
    have h := (hj _ hq _ hy).2
    rw [div_mul_cancel₀ x h0] at h
    rw [h, mul_div_cancel_right₀ _ (constantsTransport_map_ne_zero j hjb hj hy h0)]

end J

end G
end PadicSections

end
