import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.Existence

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace Uniqueness₃

variable {ka K S : Type} [Field ka] [Field K] [Algebra ka K] [CommRing S] [Algebra ka S]

theorem coeff_formula (V : B.HPlace ka K) (hV : V.deg = 1) (π : K) (hπ : B.IsUnif V π) (hπ0 : π ≠ 0)
    (ψ : K →+* HahnSeries ℚ S) (hψπ : ψ π = HahnSeries.single 1 1) (hψc : ∀ c, ψ (algebraMap ka K c) = HahnSeries.C (algebraMap ka S c))
    (hψo : ∀ w ∈ V.1, ∀ r : ℚ, r < 0 → (ψ w).coeff r = 0) (w : K) (hw : w ∈ V.1) (n : ℕ) (c : ℕ → ka) (wn : K)
    (hwn : wn ∈ V.1) (he : w = ∑ i ∈ Finset.range n, algebraMap ka K (c i) * π ^ i + π ^ n * wn) (r : ℚ) (hr : r < n) :
    (ψ w).coeff r = ∑ i ∈ Finset.range n, if r = i then algebraMap ka S (c i) else 0 := by
  have hθ : ψ w = ∑ i ∈ Finset.range n, HahnSeries.single (i : ℚ) (algebraMap ka S (c i)) +
      HahnSeries.single (n : ℚ) 1 * ψ wn := by
    rw [he, map_add, map_sum, map_mul, map_pow, hψπ, HahnSeries.single_pow]
    congr 1
    swap
    · simp
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hψc, hψπ, HahnSeries.single_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp
  rw [hθ, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, one_mul, hψo wn hwn _ (by linarith), add_zero,
    HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : r = i <;> simp [HahnSeries.coeff_single, h]

theorem eq_on_ring (V : B.HPlace ka K) (hV : V.deg = 1) (π : K) (hπ : B.IsUnif V π) (hπ0 : π ≠ 0)
    (ψ₁ ψ₂ : K →+* HahnSeries ℚ S) (h1π : ψ₁ π = HahnSeries.single 1 1) (h2π : ψ₂ π = HahnSeries.single 1 1)
    (h1c : ∀ c, ψ₁ (algebraMap ka K c) = HahnSeries.C (algebraMap ka S c))
    (h2c : ∀ c, ψ₂ (algebraMap ka K c) = HahnSeries.C (algebraMap ka S c))
    (h1o : ∀ w ∈ V.1, ∀ r : ℚ, r < 0 → (ψ₁ w).coeff r = 0) (h2o : ∀ w ∈ V.1, ∀ r : ℚ, r < 0 → (ψ₂ w).coeff r = 0)
    (w : K) (hw : w ∈ V.1) : ψ₁ w = ψ₂ w := by
  ext r
  obtain ⟨n, hn⟩ := exists_nat_gt r
  obtain ⟨c, wn, hwn, he⟩ := DegreeOnePlaceExpansion.expand V hV π hπ hπ0 w hw n
  rw [coeff_formula V hV π hπ hπ0 ψ₁ h1π h1c h1o w hw n c wn hwn he r hn,
    coeff_formula V hV π hπ hπ0 ψ₂ h2π h2c h2o w hw n c wn hwn he r hn]

theorem eq_all (V : B.HPlace ka K) (hV : V.deg = 1) (π : K) (hπ : B.IsUnif V π) (hπ0 : π ≠ 0)
    (hd : ∀ w : K, w ≠ 0 → ∃ m : ℤ, V.1.valuation w = V.1.valuation π ^ m)
    (ψ₁ ψ₂ : K →+* HahnSeries ℚ S) (h1π : ψ₁ π = HahnSeries.single 1 1) (h2π : ψ₂ π = HahnSeries.single 1 1)
    (h1c : ∀ c, ψ₁ (algebraMap ka K c) = HahnSeries.C (algebraMap ka S c))
    (h2c : ∀ c, ψ₂ (algebraMap ka K c) = HahnSeries.C (algebraMap ka S c))
    (h1o : ∀ w ∈ V.1, ∀ r : ℚ, r < 0 → (ψ₁ w).coeff r = 0) (h2o : ∀ w ∈ V.1, ∀ r : ℚ, r < 0 → (ψ₂ w).coeff r = 0) :
    ψ₁ = ψ₂ := by
  have hE := eq_on_ring V hV π hπ hπ0 ψ₁ ψ₂ h1π h2π h1c h2c h1o h2o
  ext1 w
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  obtain ⟨m, hm⟩ := hd w hw0
  have hvπ0 : V.1.valuation π ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have hw' : w * π ^ (-m) ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, map_zpow₀, hm, ← zpow_add₀ hvπ0]; simp
  have hpi : π ^ m ∈ V.1 ∨ π ^ (-m) ∈ V.1 := by
    have hp1 : V.1.valuation π ≤ 1 := le_of_lt hπ.1
    rcases le_total 0 m with h | h
    · left
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h
      rw [← V.1.valuation_le_one_iff, hj, zpow_natCast, map_pow]
      exact pow_le_one₀ zero_le hp1
    · right
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      rw [← V.1.valuation_le_one_iff, hj, zpow_natCast, map_pow]
      exact pow_le_one₀ zero_le hp1
  have h1 : w = w * π ^ (-m) * π ^ m := by rw [mul_assoc, ← zpow_add₀ hπ0]; simp
  have key : ψ₁ (w * π ^ (-m) * π ^ m) = ψ₂ (w * π ^ (-m) * π ^ m) := by
    rcases hpi with hp | hp
    · rw [map_mul ψ₁ (w * π ^ (-m)) (π ^ m), map_mul ψ₂ (w * π ^ (-m)) (π ^ m), hE _ hw', hE _ hp]
    · have hu1 : ψ₁ (π ^ m) * ψ₁ (π ^ (-m)) = 1 := by rw [← map_mul, ← zpow_add₀ hπ0]; simp
      have hu2 : ψ₂ (π ^ m) * ψ₂ (π ^ (-m)) = 1 := by rw [← map_mul, ← zpow_add₀ hπ0]; simp
      have hpm : ψ₁ (π ^ m) = ψ₂ (π ^ m) := by
        rw [hE _ hp] at hu1
        calc ψ₁ (π ^ m) = ψ₁ (π ^ m) * (ψ₂ (π ^ m) * ψ₂ (π ^ (-m))) := by rw [hu2, mul_one]
          _ = ψ₂ (π ^ m) * (ψ₁ (π ^ m) * ψ₂ (π ^ (-m))) := by ring
          _ = ψ₂ (π ^ m) := by rw [hu1, mul_one]
      rw [map_mul ψ₁ (w * π ^ (-m)) (π ^ m), map_mul ψ₂ (w * π ^ (-m)) (π ^ m), hE _ hw', hpm]
  rwa [← h1] at key

end Uniqueness₃
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
