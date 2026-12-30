import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.AdjoinedConstantsRing
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ExtensionComparison

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem le_of_mul_le_mul_right_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul_of_nonneg_right h (zero_le' : (0 : Γ) ≤ c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

section

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  (V : HPlace ka K) (W : ValuationSubring (ConstantFieldCompositum₃ ka K))
  (hW : W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1)

include hW in
theorem algebraMap_mem_constExt_valuationSubring (a : K) (ha : a ∈ V.1) : algebraMap K (ConstantFieldCompositum₃ ka K) a ∈ W := by
  rw [← hW] at ha; exact ha

include hW in
theorem valuationRingAdjoinRoots_mem {n : ℕ} (hn : 1 ≤ n) :
    ∀ y (hy : y ∈ ValuationRingAdjoinRoots ka K V.1 n), (⟨y, mem_constantFieldCompositum_of_mem_adjoinRoots V.1 hn y hy⟩ : ConstantFieldCompositum₃ ka K) ∈ W := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact algebraMap_mem_constExt_valuationSubring V W hW a ha
    · set g : ConstantFieldCompositum₃ ka K := ⟨x, mem_constantFieldCompositum_of_mem_adjoinRoots V.1 hn x (Subring.subset_closure (Or.inr hx))⟩
      have hx' : x ^ (Nat.card ka ^ n) = x := hx
      have hg : g ^ (Nat.card ka ^ n) = g := Subtype.ext (by simpa [g] using hx')
      rw [← ValuationSubring.valuation_le_one_iff]
      by_contra h1
      rw [not_le] at h1
      have hq : 1 < Nat.card ka ^ n := Nat.one_lt_pow (by omega) Finite.one_lt_card
      have h3 : 1 * W.valuation g < W.valuation g * W.valuation g :=
        mul_lt_mul_of_pos_right h1 (lt_trans zero_lt_one h1)
      have h4 : W.valuation g ^ 2 ≤ W.valuation g ^ (Nat.card ka ^ n) :=
        pow_le_pow_right' h1.le (by omega)
      rw [← map_pow W.valuation g (Nat.card ka ^ n), hg] at h4
      rw [one_mul, ← pow_two] at h3
      exact lt_irrefl _ (h3.trans_le h4)
  | zero => exact W.zero_mem
  | one => exact W.one_mem
  | add x y hx hy ihx ihy => exact W.add_mem _ _ ihx ihy
  | neg x hx ihx => exact W.neg_mem _ ihx
  | mul x y hx hy ihx ihy => exact W.mul_mem _ _ ihx ihy

theorem constExt_frobenius_sub_eq_unif_mul {t : K} (ht : IsUnif V t) {D : ℕ}
    (hD : ∀ a : K, a ∈ V.1 → V.1.valuation (a ^ (Nat.card ka ^ D) - a) < 1) {n : ℕ} (hn : 1 ≤ n)
    (z : ConstantFieldCompositum₃ ka K) (hz : (z : AlgebraicClosure K) ∈ ValuationRingAdjoinRoots ka K V.1 n) :
    ∃ w : ConstantFieldCompositum₃ ka K, (w : AlgebraicClosure K) ∈ ValuationRingAdjoinRoots ka K V.1 n ∧
      z ^ (Nat.card ka ^ (n * D)) - z = algebraMap K (ConstantFieldCompositum₃ ka K) t * w := by
  obtain ⟨w, hw, e⟩ := adjoinRoots_frobenius_sub_eq_unif_mul V ht hD n _ hz
  refine ⟨⟨w, mem_constantFieldCompositum_of_mem_adjoinRoots V.1 hn w hw⟩, hw, Subtype.ext ?_⟩
  simpa using e

include hW in
theorem aeval_mem_of_coeff_mem_place (z : ConstantFieldCompositum₃ ka K) (hz : z ∈ W) (p : K[X]) (hp : ∀ i, p.coeff i ∈ V.1) :
    aeval z p ∈ W := by
  rw [aeval_eq_sum_range]
  refine sum_mem (fun i _ => ?_)
  rw [Algebra.smul_def]
  exact W.mul_mem _ _ (algebraMap_mem_constExt_valuationSubring V W hW _ (hp i)) (W.pow_mem hz _)

include hW in
theorem valuation_algebraMap_eq_one_of_inv_mem (u : K) (hu0 : u ≠ 0) (hu : u ∈ V.1) (hui : u⁻¹ ∈ V.1) :
    W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) u) = 1 := by
  have h1 := (W.valuation_le_one_iff _).2 (algebraMap_mem_constExt_valuationSubring V W hW u hu)
  have h2 := (W.valuation_le_one_iff _).2 (algebraMap_mem_constExt_valuationSubring V W hW _ hui)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) u) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hu0)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

include hW in
theorem exists_valuation_unif_pow_le (hK : IsFunField ka K) {t : K} (ht : IsUnif V t) (z : ConstantFieldCompositum₃ ka K)
    (hz0 : z ≠ 0) (hz : z ∈ W) :
    ∃ m : ℕ, W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) t) ^ m ≤ W.valuation z := by
  have hzi : IsIntegral K z :=
    IntermediateField.isIntegral_iff.2 (Algebra.IsIntegral.isIntegral _)
  have hP0 := minpoly.coeff_zero_ne_zero hzi hz0
  obtain ⟨M, hM⟩ := exists_unif_pow_mul_mem_forall_le hK V ht (fun i => (minpoly K z).coeff i) (minpoly K z).natDegree
  set Q : K[X] := C (t ^ M) * minpoly K z with hQ
  have hQc : ∀ i, Q.coeff i ∈ V.1 := by
    intro i
    rw [hQ, coeff_C_mul]
    by_cases hi : i ≤ (minpoly K z).natDegree
    · exact hM i hi
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact V.1.zero_mem
  have hQz : aeval z Q = 0 := by rw [hQ, map_mul, minpoly.aeval, mul_zero]
  have e := divX_mul_X_add Q
  have e2 : aeval z (divX Q) * z + algebraMap K (ConstantFieldCompositum₃ ka K) (Q.coeff 0) = 0 := by
    have := congrArg (aeval z) e
    rw [hQz, map_add, map_mul, aeval_X, aeval_C] at this
    exact this
  have hdW : aeval z (divX Q) ∈ W := aeval_mem_of_coeff_mem_place V W hW z hz _ (fun i => by
    rw [coeff_divX]; exact hQc _)
  have e3 : algebraMap K (ConstantFieldCompositum₃ ka K) (Q.coeff 0) = -(aeval z (divX Q) * z) :=
    eq_neg_of_add_eq_zero_right e2
  have hle : W.valuation (algebraMap K (ConstantFieldCompositum₃ ka K) (Q.coeff 0)) ≤ W.valuation z := by
    rw [e3, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left zero_le' ((W.valuation_le_one_iff _).2 hdW)
  have hv0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hc0 : Q.coeff 0 ≠ 0 := by
    rw [hQ, coeff_C_mul]; exact mul_ne_zero (pow_ne_zero _ ht0) hP0
  obtain ⟨m, u, hu, hui, hcu⟩ := exists_unit_mul_unif_pow hK V ht _ (hQc 0) hc0
  have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at hcu; exact hc0 hcu
  refine ⟨m, ?_⟩
  rw [hcu, map_mul, map_mul, valuation_algebraMap_eq_one_of_inv_mem V W hW u hu0 hu hui, one_mul, map_pow, map_pow] at hle
  exact hle

end

end G
end PadicSections

end
