import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

theorem mem_valuationSubring_of_monic_root₂ {L : Type} [Field L] (B : ValuationSubring L) (p : L[X])
    (hp : p.Monic) (hc : ∀ i, p.coeff i ∈ B) (x : L) (hx : p.eval x = 0) : x ∈ B := by
  by_contra hxB
  have hx0 : x ≠ 0 := fun h => hxB (h ▸ B.zero_mem)
  have hinv : B.valuation x⁻¹ < 1 := by
    have h1 : 1 < B.valuation x := by
      rw [← not_le, B.valuation_le_one_iff]; exact hxB
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  set n := p.natDegree
  have hsum : p.eval x = ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := Polynomial.eval_eq_sum_range x
  have key : (1 : L) + ∑ i ∈ Finset.range n, p.coeff i * x⁻¹ ^ (n - i) = 0 := by
    have h2 : x⁻¹ ^ n * p.eval x = 0 := by rw [hx, mul_zero]
    rw [hsum, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, mul_add, Finset.mul_sum] at h2
    rw [← h2, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := (Finset.mem_range.1 hi).le
      have : x⁻¹ ^ n = x⁻¹ ^ (n - i) * x⁻¹ ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      have h5 : x ^ i * x⁻¹ ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
      rw [this]
      linear_combination (-(p.coeff i * x⁻¹ ^ (n - i))) * h5
    · rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow]
  have hlt : B.valuation (∑ i ∈ Finset.range n, p.coeff i * x⁻¹ ^ (n - i)) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [map_mul, map_pow]
    have hc1 : B.valuation (p.coeff i) ≤ 1 := (B.valuation_le_one_iff _).2 (hc i)
    have hp1 : B.valuation x⁻¹ ^ (n - i) < 1 := pow_lt_one₀ zero_le hinv (by omega)
    calc B.valuation (p.coeff i) * B.valuation x⁻¹ ^ (n - i) ≤ 1 * B.valuation x⁻¹ ^ (n - i) :=
          mul_le_mul_of_nonneg_right hc1 zero_le
      _ < 1 := by rw [one_mul]; exact hp1
  have : (1 : L) = -(∑ i ∈ Finset.range n, p.coeff i * x⁻¹ ^ (n - i)) := eq_neg_of_add_eq_zero_left key
  have h3 := congrArg B.valuation this
  rw [Valuation.map_neg, map_one] at h3
  exact (lt_irrefl _ (h3 ▸ hlt))


theorem comap_ne_top_of_isAlgebraic₂ {F F' : Type} [Field F] [Field F'] [Algebra F F']
    [Algebra.IsAlgebraic F F'] (B : ValuationSubring F') (hB : B ≠ ⊤) :
    B.comap (algebraMap F F') ≠ ⊤ := by
  intro h
  apply hB
  rw [eq_top_iff]
  intro x _
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  refine mem_valuationSubring_of_monic_root₂ B ((minpoly F x).map (algebraMap F F'))
    ((minpoly.monic hi).map _) (fun i => ?_) x ?_
  · rw [Polynomial.coeff_map]
    have : (minpoly F x).coeff i ∈ B.comap (algebraMap F F') := h ▸ ValuationSubring.mem_top _
    exact this
  · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]

def PlaceBelowAlgebraic {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsAlgebraic F F'] (P : HPlace K F') :
    HPlace K F :=
  ⟨P.1.comap (algebraMap F F'), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact P.2.1 c,
    comap_ne_top_of_isAlgebraic₂ P.1 P.2.2⟩

theorem placeBelowAlgebraic_val {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F]
    [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsAlgebraic F F']
    (P : HPlace K F') : (PlaceBelowAlgebraic (F := F) P).1 = P.1.comap (algebraMap F F') := rfl

theorem valuation_le_iff_div_mem₂ {F : Type} [Field F] (A : ValuationSubring F) (a b : F) (hb : b ≠ 0) :
    A.valuation a ≤ A.valuation b ↔ a / b ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀]
  have : A.valuation b ≠ 0 := by simpa using hb
  constructor
  · intro h; exact div_le_one_of_le₀ h zero_le
  · intro h
    have hb' : 0 < A.valuation b := zero_lt_iff.2 this
    exact (div_le_one₀ hb').1 h

theorem valuation_lt_one_iff_inv_notMem₄ {F : Type} [Field F] (A : ValuationSubring F) (a : F) (ha : a ≠ 0) :
    A.valuation a < 1 ↔ a⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀, not_le]
  have : A.valuation a ≠ 0 := by simpa using ha
  rw [one_lt_inv₀ (zero_lt_iff.2 this)]

theorem unif_down {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F]
    [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] (P : HPlace K F')
    (Q : HPlace K F) (hQ : Q.1 = P.1.comap (algebraMap F F')) (t : F)
    (ht : IsUnif P (algebraMap F F' t)) : IsUnif Q t := by
  have ht0 : t ≠ 0 := by
    intro h; have := Voc_unif_ne_zero P ht; rw [h, map_zero, map_zero] at this; exact this rfl
  have hphi : ∀ x : F, x ∈ Q.1 ↔ algebraMap F F' x ∈ P.1 := fun x => by
    rw [hQ]; exact ValuationSubring.mem_comap
  have hlt : ∀ x : F, x ≠ 0 → (Q.1.valuation x < 1 ↔ P.1.valuation (algebraMap F F' x) < 1) :=
    fun x hx => by
      rw [valuation_lt_one_iff_inv_notMem₄ _ _ hx, valuation_lt_one_iff_inv_notMem₄ _ _ ((_root_.map_ne_zero _).2 hx), hphi,
        map_inv₀]
  refine ⟨(hlt t ht0).2 ht.1, fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]; exact zero_le
  rw [valuation_le_iff_div_mem₂ _ _ _ ht0, hphi, map_div₀, ← valuation_le_iff_div_mem₂ _ _ _ ((_root_.map_ne_zero _).2 ht0)]
  exact ht.2 _ ((hlt a ha0).1 ha)

end G
end PadicSections
