import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.RootOfUnityNorm

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Finset

theorem valuation_algebraMap_lt_one₂ {K F : Type*} [NormedField K] [Field F] [Algebra K F] (U : ValuationSubring F)
    (hU : ∀ c : K, algebraMap K F c ∈ U ↔ ‖c‖ ≤ 1) {c : K} (hc : ‖c‖ < 1) : U.valuation (algebraMap K F c) < 1 := by
  rcases eq_or_ne c 0 with rfl | h0
  · simp
  refine lt_of_not_ge fun h => ?_
  have h1 : algebraMap K F c⁻¹ ∈ U := by
    rw [← U.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ h
  rw [hU, norm_inv, inv_le_one₀ (norm_pos_iff.2 h0)] at h1
  exact absurd hc h1.not_gt

theorem exists_disc_expansion_prod_zpow {K F ι : Type*} [NormedField K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (U : ValuationSubring F)
    (hU : ∀ c : K, algebraMap K F c ∈ U ↔ ‖c‖ ≤ 1) {b : ι → K} {e : ι → ℤ} {κ ρ μ A : K} {x : F} (hx : x ∈ U)
    (hb : ∀ i, ‖κ‖ ≤ ‖b i‖) (h0 : ∑ i, e i / b i = 0) (hA : ∑ i, e i / b i ^ 2 = A) (hρ : ρ ^ 2 * A = 2 * μ)
    (h1 : ‖ρ‖ < ‖κ‖) (h2 : ‖ρ‖ < ‖A * κ ^ 3‖) :
    ∃ G ∈ U, U.valuation (G - x ^ 2) < 1 ∧
      (∏ i, (algebraMap K F (b i) + algebraMap K F ρ * x) ^ e i) / algebraMap K F (∏ i, b i ^ e i) = 1 - algebraMap K F μ * G := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hκ : 0 < ‖κ‖ := (norm_nonneg _).trans_lt h1
  have hA' : 0 < ‖A * κ ^ 3‖ := (norm_nonneg _).trans_lt h2
  have hb0 : ∀ i, algebraMap K F (b i) ≠ 0 := fun i => (map_ne_zero _).2 (norm_pos_iff.1 (hκ.trans_le (hb i)))
  have hκ0 : algebraMap K F κ ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 hκ)
  have hA0 : algebraMap K F A ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul (norm_pos_iff.1 hA'))
  have hr := valuation_algebraMap_lt_one₂ U hU (c := ρ / κ) (by rw [norm_div, div_lt_one hκ]; exact h1)
  have hε := valuation_algebraMap_lt_one₂ U hU (c := ρ / (A * κ ^ 3)) (by rw [norm_div, div_lt_one hA']; exact h2)
  have k0 := congrArg (algebraMap K F) h0
  have kA := congrArg (algebraMap K F) hA
  have kρ := congrArg (algebraMap K F) hρ
  simp only [map_sum, map_div₀, map_pow, map_intCast, map_zero, map_mul, map_ofNat] at k0 kA kρ
  obtain ⟨q, hq, h⟩ := exists_taylor_expansion_prod_zpow U (β := fun i => algebraMap K F (κ / b i) * x) e hr
    (fun i => U.mul_mem _ _ ((hU _).2 (by rw [norm_div, div_le_one (hκ.trans_le (hb i))]; exact hb i)) hx) (by
      rw [← mul_zero (algebraMap K F κ * x), ← k0, mul_sum]
      exact sum_congr rfl fun i _ => by rw [map_div₀]; ring)
  have h3 := valuation_mul_lt_one_of_mem₇ U hε (U.mul_mem _ _ (ofNat_mem U 2) hq)
  refine ⟨x ^ 2 - algebraMap K F (ρ / (A * κ ^ 3)) * (2 * q), sub_mem (pow_mem hx 2) ((U.valuation_le_one_iff _).1 h3.le), ?_, ?_⟩
  · rwa [sub_sub_cancel_left, Valuation.map_neg]
  have h4 : ∑ i, (e i : F) * (algebraMap K F (κ / b i) * x) ^ 2 = (algebraMap K F κ * x) ^ 2 * algebraMap K F A := by
    rw [← kA, mul_sum]
    exact sum_congr rfl fun i _ => by rw [map_div₀]; ring
  have h5 : (∏ i, (algebraMap K F (b i) + algebraMap K F ρ * x) ^ e i) / algebraMap K F (∏ i, b i ^ e i) =
      ∏ i, (1 + algebraMap K F (ρ / κ) * (algebraMap K F (κ / b i) * x)) ^ e i := by
    rw [map_prod, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hb0 i
    rw [map_zpow₀, ← div_zpow, map_div₀, map_div₀]
    congr 1
    field_simp
  rw [h5]
  apply mul_left_cancel₀ (two_ne_zero (α := F))
  rw [h, h4, mul_sub 2, ← mul_assoc 2 (algebraMap K F μ), ← kρ]
  simp only [map_div₀, map_mul, map_pow]
  field_simp
  ring

end ProPGrothendieck.AbsoluteGenusZero.N
