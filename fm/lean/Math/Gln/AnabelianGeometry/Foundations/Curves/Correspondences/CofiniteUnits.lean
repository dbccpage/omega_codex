import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main02
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
namespace CorrespondenceCofiniteUnits
open PadicSections.B
theorem int_le {K : Type} [Field K] (U : ValuationSubring K) (x : K) (d : ℕ) (a : ℕ → K) (ha : ∀ i < d, U.valuation (a i) ≤ 1)
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) : U.valuation x ≤ 1 := by
  by_contra hx; rw [not_le] at hx
  have hx0 : U.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have hlt : U.valuation (∑ i ∈ Finset.range d, a i * x ^ i) < U.valuation (x ^ d) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, map_pow]
    calc U.valuation (a i) * U.valuation x ^ i ≤ U.valuation x ^ i := mul_le_of_le_one_left' (ha i hi)
      _ < U.valuation x ^ d := pow_lt_pow_right₀ hx hi
  have := Valuation.map_add_eq_of_lt_left U.valuation hlt
  rw [h, map_zero] at this
  exact (pow_ne_zero d hx0) (by rw [map_pow] at this; exact this.symm)
end CorrespondenceCofiniteUnits

namespace CorrespondenceCofiniteUnits
open PadicSections.B
variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra Ω F] [Algebra F K]
theorem mem_of_int (U : ValuationSubring K) (Q : HPlace Ω F) (hQU : ∀ a ∈ Q.1, algebraMap F K a ∈ U) {x : K} (p : F[X])
    (hp : p.Monic) (hcoef : ∀ i, p.coeff i ∈ Q.1) (hx : aeval x p = 0) : x ∈ U := by
  rw [← U.valuation_le_one_iff]
  refine int_le U x p.natDegree (fun i => algebraMap F K (p.coeff i)) (fun i _ => (U.valuation_le_one_iff _).2 (hQU _ (hcoef i))) ?_
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul, add_comm] at hx
  rw [← hx]; congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
theorem unit_of (U : ValuationSubring K) (Q : HPlace Ω F) (hQU : ∀ a ∈ Q.1, algebraMap F K a ∈ U) {x : K} (hx0 : x ≠ 0)
    (p : F[X]) (hp : p.Monic) (hcoef : ∀ i, p.coeff i ∈ Q.1) (hp0 : p.coeff 0 ≠ 0) (h0 : (p.coeff 0)⁻¹ ∈ Q.1) (hx : aeval x p = 0) :
    U.valuation x = 1 := by
  have hxU := mem_of_int U Q hQU p hp hcoef hx
  set d := p.natDegree
  set c : ℕ → K := fun j => algebraMap F K (p.coeff j)
  have hc0 : c 0 ≠ 0 := (_root_.map_ne_zero _).2 hp0
  have hsum : ∑ j ∈ Finset.range (d + 1), c j * x ^ j = 0 := by
    rw [← hx, aeval_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]
  have key : ∀ j ≤ d, x ^ j * x⁻¹ ^ d = x⁻¹ ^ (d - j) := by
    intro j hj; rw [inv_pow, inv_pow, pow_sub₀ x hx0 hj, mul_inv, inv_inv, mul_comm]
  have h2 : ∑ i ∈ Finset.range (d + 1), (c 0)⁻¹ * c (d - i) * x⁻¹ ^ i = 0 := by
    have := congrArg (fun s => (c 0)⁻¹ * x⁻¹ ^ d * s) hsum
    simp only [mul_zero, Finset.mul_sum] at this
    rw [← this, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hdi : d + 1 - 1 - i = d - i := by omega
    rw [hdi, show d - (d - i) = i by omega, ← key i (by omega)]; ring
  rw [Finset.sum_range_succ, Nat.sub_self, show (c 0)⁻¹ * c 0 = 1 from inv_mul_cancel₀ hc0, one_mul, add_comm] at h2
  have hinv : U.valuation x⁻¹ ≤ 1 := by
    refine int_le U x⁻¹ d (fun i => (c 0)⁻¹ * c (d - i)) (fun i _ => ?_) h2
    rw [map_mul]
    refine mul_le_one' ?_ ((U.valuation_le_one_iff _).2 (hQU _ (hcoef _)))
    rw [← map_inv₀]; exact (U.valuation_le_one_iff _).2 (hQU _ h0)
  have h1 := (U.valuation_le_one_iff _).2 hxU
  rw [map_inv₀] at hinv
  have hv0 : U.valuation x ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hx0
  exact le_antisymm h1 (by
    by_contra hlt; rw [not_le] at hlt
    exact absurd (one_lt_inv₀ (zero_lt_iff.2 hv0) |>.2 hlt) (not_lt.2 hinv))
end CorrespondenceCofiniteUnits

namespace CorrespondenceCofiniteUnits
open PadicSections.B
variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra Ω F] [Algebra F K]
theorem unit_cof [IsAlgClosed Ω] (hF : IsFunField Ω F) {x : K} (hx0 : x ≠ 0) (hxi : IsIntegral F x) :
    ∀ᶠ Q : HPlace Ω F in Filter.cofinite, ∀ U : ValuationSubring K, (∀ a ∈ Q.1, algebraMap F K a ∈ U) → U.valuation x = 1 := by
  set p := minpoly F x
  have hp0 : p.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxi hx0
  set B : Set (HPlace Ω F) := ⋃ i ∈ (Finset.range (p.natDegree + 1)).filter (fun i => p.coeff i ≠ 0),
    {Q : HPlace Ω F | Q.1.valuation (p.coeff i) ≠ 1}
  have hB : B.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_
    exact ZeroSetFiniteness.finite_valuation_ne_one₂ hF (Finset.mem_filter.1 hi).2
  rw [Filter.eventually_cofinite]
  refine hB.subset fun Q hQ => ?_
  by_contra hQB
  apply hQ
  intro U hQU
  have hmem : ∀ i, p.coeff i ∈ Q.1 := by
    intro i
    by_cases h0 : p.coeff i = 0
    · rw [h0]; exact zero_mem _
    by_cases hi : i ≤ p.natDegree
    · have : Q.1.valuation (p.coeff i) = 1 := by
        by_contra hne; apply hQB
        exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h0⟩) hne
      rw [← Q.1.valuation_le_one_iff, this]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _
  have hv0 : Q.1.valuation (p.coeff 0) = 1 := by
    by_contra hne; apply hQB
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp0⟩) hne
  have hinv : (p.coeff 0)⁻¹ ∈ Q.1 := by rw [← Q.1.valuation_le_one_iff, map_inv₀, hv0, inv_one]
  exact unit_of U Q hQU hx0 p (minpoly.monic hxi) hmem hp0 hinv (minpoly.aeval F x)
end CorrespondenceCofiniteUnits
end PadicSections.G.LocalCurveModels
