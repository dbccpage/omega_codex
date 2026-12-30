import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open B Polynomial

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

abbrev PlaceMaximalSubmodule (V : HPlace ka K) : Submodule ka V.ring := (V.max).comap V.ring.subtype

theorem mem_placeMaximalSubmodule_iff (V : HPlace ka K) (w : V.ring) :
    w ∈ PlaceMaximalSubmodule V ↔ V.1.valuation (w : K) < 1 := Iff.rfl

theorem aeval_mem_place_of_mem (V : HPlace ka K) {z : K} (hz : z ∈ V.1) (p : ka[X]) :
    aeval z p ∈ V.1 := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun k _ => ?_
  rw [Algebra.smul_def]
  exact V.1.mul_mem _ _ (V.2.1 _) (pow_mem hz k)

theorem sum_coeff_zero_smul_mem_placeMaximalSubmodule (V : HPlace ka K) {z : K} (hzV : z ∈ V.1) (hzm : V.1.valuation z < 1)
    {ι : Type} [Fintype ι] (v : ι → V.ring) (Q : ι → ka[X])
    (h : ∑ i, aeval z (Q i) * (v i : K) = 0) :
    (∑ i, (Q i).coeff 0 • v i) ∈ PlaceMaximalSubmodule V := by
  rw [mem_placeMaximalSubmodule_iff]
  have hS : (∑ i, aeval z (divX (Q i)) * (v i : K)) ∈ V.1 :=
    sum_mem fun i _ => V.1.mul_mem _ _ (aeval_mem_place_of_mem V hzV _) (v i).2
  have e : ∀ i, algebraMap ka K ((Q i).coeff 0) * (v i : K) =
      aeval z (Q i) * (v i : K) - z * (aeval z (divX (Q i)) * (v i : K)) := by
    intro i
    have e0 : aeval z (Q i) = aeval z (divX (Q i)) * z + algebraMap ka K ((Q i).coeff 0) := by
      conv_lhs => rw [← divX_mul_X_add (Q i)]
      simp
    rw [e0]; ring
  have key : ((∑ i, (Q i).coeff 0 • v i : V.ring) : K) =
      -(z * ∑ i, aeval z (divX (Q i)) * (v i : K)) := by
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, Algebra.smul_def]
    simp only [e, Finset.sum_sub_distrib, h, ← Finset.mul_sum]
    ring
  rw [key, Valuation.map_neg, Valuation.map_mul]
  calc V.1.valuation z * V.1.valuation (∑ i, aeval z (divX (Q i)) * (v i : K))
      ≤ V.1.valuation z * 1 := by gcongr; exact (V.1.valuation_le_one_iff _).2 hS
    _ < 1 := by simpa using hzm

end G
end PadicSections

namespace PadicSections
namespace G

open B Polynomial

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem sum_aeval_mul_ne_zero_of_linearIndependent (V : HPlace ka K) {z : K} (hz0 : z ≠ 0) (hzm : V.1.valuation z < 1)
    {ι : Type} [Fintype ι] (v : ι → V.ring)
    (hli : LinearIndependent ka (fun i => (Submodule.Quotient.mk (v i) : V.ring ⧸ PlaceMaximalSubmodule V))) :
    ∀ (d : ℕ) (Q : ι → ka[X]), (∀ i, (Q i).natDegree ≤ d) → (∃ j, Q j ≠ 0) →
      ∑ i, aeval z (Q i) * (v i : K) = 0 → False := by
  have hzV : z ∈ V.1 := (V.1.valuation_le_one_iff _).1 hzm.le
  have hc : ∀ Q : ι → ka[X], ∑ i, aeval z (Q i) * (v i : K) = 0 → ∀ i, (Q i).coeff 0 = 0 := by
    intro Q h i
    have hm := sum_coeff_zero_smul_mem_placeMaximalSubmodule V hzV hzm v Q h
    have h0 : ∑ i, (Q i).coeff 0 • (Submodule.Quotient.mk (v i) : V.ring ⧸ PlaceMaximalSubmodule V) = 0 := by
      simp only [← Submodule.Quotient.mk_smul]
      have e := (Submodule.Quotient.mk_eq_zero (PlaceMaximalSubmodule V)).2 hm
      rw [← Submodule.mkQ_apply, map_sum] at e
      simpa only [Submodule.mkQ_apply] using e
    exact Fintype.linearIndependent_iff.1 hli _ h0 i
  intro d
  induction d with
  | zero =>
    intro Q hd ⟨j, hj⟩ h
    apply hj
    rw [eq_C_of_natDegree_le_zero (hd j), hc Q h j, C_0]
  | succ d ih =>
    intro Q hd ⟨j, hj⟩ h
    have h0 := hc Q h
    have eQ : ∀ i, Q i = divX (Q i) * X := by
      intro i
      conv_lhs => rw [← divX_mul_X_add (Q i)]
      rw [h0 i, C_0, add_zero]
    refine ih (fun i => divX (Q i)) (fun i => ?_) ⟨j, fun hj' => hj ?_⟩ ?_
    · rw [natDegree_divX_eq_natDegree_tsub_one]; have := hd i; omega
    · rw [eQ j, hj', zero_mul]
    · have e2 : ∑ i, aeval z (Q i) * (v i : K) = z * ∑ i, aeval z (divX (Q i)) * (v i : K) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [eQ i]
        simp only [map_mul, aeval_X]
        ring
      rw [e2] at h
      exact (mul_eq_zero.1 h).resolve_left hz0

end G
end PadicSections
