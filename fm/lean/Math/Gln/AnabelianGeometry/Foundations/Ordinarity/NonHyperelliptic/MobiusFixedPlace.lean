import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.NestedValuationRings
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RationalPlaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.MobiusTransformation

universe u

namespace PadicSections
namespace O
open PadicSections.B Polynomial

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_fixed_place_of_maximalIdeal_stable {τ : ConstantPreservingAut₃ k F} {x z : F} (hz : Transcendental k z)
    (hxz : x ∈ IntermediateField.adjoin k {z})
    (hτz : ∀ V : HPlace k F, V.1.valuation z < 1 → V.1.valuation (τ.σ z) < 1) :
    ∃ V : HPlace k F, ∀ y ∈ IntermediateField.adjoin k {x}, (τ.σ y ∈ V.1 ↔ y ∈ V.1) := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hz isAlgebraic_zero
  obtain ⟨V, hV⟩ := exists_place_valuation_lt_one₂ hz
  refine ⟨V, fun y hy => ?_⟩
  set W := HPlace.push τ.inv V with hWdef
  have hW : W.1.valuation z < 1 := by
    have h1 := (HPlace.push_lt_iff τ.inv V z 1).2 (by simpa [ConstantPreservingAut₃.inv] using hτz V hV)
    rwa [map_one] at h1
  have hmem : y ∈ W.1 ↔ τ.σ y ∈ V.1 := by
    simp [hWdef, HPlace.push, ConstantPreservingAut₃.inv, ValuationSubring.mem_comap]
  have hyz : y ∈ IntermediateField.adjoin k {z} :=
    (IntermediateField.adjoin_simple_le_iff.2 hxz) hy
  rw [← hmem]
  exact mem_iff_mem_of_mem_adjoin_of_zeros hz0 hW hV y hyz

end

theorem mobiusFixesPlace_holds : MobiusFixesPlace.{u} := by
  intro k F _ _ _ _ hF x hx τ n hn hc hper hkeep
  classical
  have hxt : Transcendental k x := transcendental_of_finrank_adjoin_ne_zero hF (by omega)
  set A := algebraMap k F with hAdef
  have hconst : ∀ s : k, x ≠ A s := fun s h => hxt (h ▸ isAlgebraic_algebraMap s)
  have hnc : ∀ s : k, τ.σ x ≠ A s := by
    intro s h
    apply hconst s
    have h1 := congrArg τ.σ.symm h
    rw [RingEquiv.symm_apply_apply] at h1
    rw [h1]
    exact (RingEquiv.symm_apply_eq _).2 (hc s).symm
  have hvc : ∀ (V : HPlace k F) (s : k), s ≠ 0 → V.1.valuation (A s) = 1 :=
    fun V s hs => PadicSections.Y.place_valuation_algebraMap_eq_one₂₇ V hs
  have hvle : ∀ (V : HPlace k F) (s : k), V.1.valuation (A s) ≤ 1 :=
    fun V s => (V.1.valuation_le_one_iff _).2 (V.2.1 s)
  obtain ⟨p, q, hp1, hq1, hq0, hτx⟩ := exists_mobius_of_finite_order hxt τ n hn hc hper hkeep
  have hpe : aeval x p = A (p.coeff 1) * x + A (p.coeff 0) := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp1]
    simp [hAdef]
  have hqe : aeval x q = A (q.coeff 1) * x + A (q.coeff 0) := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq1]
    simp [hAdef]
  set a := p.coeff 1
  set b := p.coeff 0
  set c := q.coeff 1
  set d := q.coeff 0
  have hden0 : A c * x + A d ≠ 0 := hqe ▸ hq0
  have hrel : τ.σ x * (A c * x + A d) = A a * x + A b := by
    rw [hτx, ← hpe, ← hqe, div_mul_cancel₀ _ hq0]
  have hτx0 : τ.σ x ≠ 0 := by simpa using hnc 0
  by_cases hc0 : c = 0
  · have hd0 : d ≠ 0 := by
      intro h; apply hden0; simp [hc0, h]
    have hrel' : τ.σ x * A d = A a * x + A b := by simpa [hc0] using hrel
    have ha0 : a ≠ 0 := by
      intro h
      apply hnc (b / d)
      rw [h, map_zero, zero_mul, zero_add] at hrel'
      rw [map_div₀, eq_div_iff (by simpa [hAdef] using hd0)]
      exact hrel'
    refine exists_fixed_place_of_maximalIdeal_stable (z := x⁻¹) (fun h => hxt (IsAlgebraic.inv_iff.1 h)) ?_ ?_
    · have h1 := inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)
      simpa using h1
    · intro V hV
      have hx0 : x ≠ 0 := by simpa using hconst 0
      rw [valuation_lt_one_iff_inv_not_mem₁₁ _ (inv_ne_zero hx0), inv_inv] at hV
      have hv1 : 1 < V.1.valuation x := by
        rw [← not_le, V.1.valuation_le_one_iff]; exact hV
      rw [map_inv₀, valuation_lt_one_iff_inv_not_mem₁₁ _ (inv_ne_zero hτx0), inv_inv, ← V.1.valuation_le_one_iff,
        not_le]
      have h2 : V.1.valuation (A a * x + A b) = V.1.valuation x := by
        rw [Valuation.map_add_eq_of_lt_left, map_mul, hvc V a ha0, one_mul]
        rw [map_mul, hvc V a ha0, one_mul]
        exact (hvle V b).trans_lt hv1
      have h3 := congrArg V.1.valuation hrel'
      rw [map_mul, hvc V d hd0, mul_one, h2] at h3
      rw [h3]; exact hv1
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (C c * X ^ 2 + C (d - a) * X + C (-b))
      (by rw [degree_quadratic hc0]; decide)
    have hq : c * t ^ 2 + (d - a) * t - b = 0 := by
      have h1 : (C c * X ^ 2 + C (d - a) * X + C (-b)).eval t = 0 := ht
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h1
      linear_combination h1
    have hct : c * t + d ≠ 0 := by
      intro h
      have hat : a * t + b = 0 := by linear_combination t * h - hq
      apply hnc (a / c)
      have hx' : x - A t ≠ 0 := sub_ne_zero.2 (hconst t)
      have e1 : A d = -(A c * A t) := by
        rw [← map_mul, ← map_neg]; congr 1; linear_combination h
      have e2 : A b = -(A a * A t) := by
        rw [← map_mul, ← map_neg]; congr 1; linear_combination hat
      rw [e1, e2] at hrel
      have h3 : τ.σ x * A c * (x - A t) = A a * (x - A t) := by linear_combination hrel
      have h4 := mul_right_cancel₀ hx' h3
      rw [map_div₀, eq_div_iff (by simpa [hAdef] using hc0)]
      exact h4
    refine exists_fixed_place_of_maximalIdeal_stable (z := x - A t) ?_ ?_ ?_
    · intro h
      obtain ⟨r, hr⟩ := hF.2.2 _ h
      apply hconst (r + t)
      rw [map_add, hr]; ring
    · have h1 := add_mem (IntermediateField.mem_adjoin_simple_self k (x - A t))
        (IntermediateField.algebraMap_mem (IntermediateField.adjoin k {x - A t}) t)
      convert h1 using 1
      rw [hAdef]; ring
    · intro V hV
      have hqA : A c * A t ^ 2 + (A d - A a) * A t - A b = 0 := by
        have h1 := congrArg A hq
        simpa [map_sub, map_add, map_mul, map_pow] using h1
      have hτz : τ.σ (x - A t) = τ.σ x - A t := by rw [map_sub, hc t]
      have hkey : (τ.σ x - A t) * (A c * (x - A t) + A (c * t + d)) =
          A (a - c * t) * (x - A t) := by
        simp only [map_add, map_mul, map_sub]
        linear_combination hrel - hqA
      have hden : V.1.valuation (A c * (x - A t) + A (c * t + d)) = 1 := by
        rw [Valuation.map_add_eq_of_lt_right, hvc V _ hct]
        rw [hvc V _ hct, map_mul]
        exact (mul_le_of_le_one_left' (hvle V c)).trans_lt hV
      have h3 := congrArg V.1.valuation hkey
      rw [map_mul, hden, mul_one, map_mul] at h3
      rw [hτz, h3]
      exact (mul_le_of_le_one_left' (hvle V _)).trans_lt hV

end O
end PadicSections
