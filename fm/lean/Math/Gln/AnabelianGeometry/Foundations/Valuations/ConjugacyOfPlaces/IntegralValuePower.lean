import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.SeparatingInvariant

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

private theorem exists_pow_eq_valuation_of_terms_eq (W : ValuationSubring A) {u : W.ValueGroup} (hu : u ≠ 0)
    {ci cj : E} (hci : ci ≠ 0) (hcj : cj ≠ 0) {i j : ℕ} (hij : i < j)
    (h : W.valuation (algebraMap E A ci) * u ^ i = W.valuation (algebraMap E A cj) * u ^ j) :
    ∃ c : E, c ≠ 0 ∧ u ^ (j - i) = W.valuation (algebraMap E A c) := by
  refine ⟨ci * cj⁻¹, mul_ne_zero hci (inv_ne_zero hcj), ?_⟩
  have hvj : W.valuation (algebraMap E A cj) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hcj
  have hui : u ^ i ≠ 0 := pow_ne_zero _ hu
  have e : W.valuation (algebraMap E A (ci * cj⁻¹)) * W.valuation (algebraMap E A cj) =
      W.valuation (algebraMap E A ci) := by
    rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hcj, mul_one]
  apply mul_right_cancel₀ hvj
  rw [e]
  apply mul_right_cancel₀ hui
  rw [h, mul_comm (u ^ (j - i)), mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]

theorem exists_valuation_pow_eq_algebraMap_of_isIntegral (W : ValuationSubring A) {a : A} (ha : a ≠ 0) (hint : IsIntegral E a) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ c : E, c ≠ 0 ∧ W.valuation a ^ n = W.valuation (algebraMap E A c) := by
  classical
  obtain ⟨P, hPm, hP⟩ := hint
  set d := P.natDegree with hd
  set s := Finset.range (d + 1) with hs
  set f : ℕ → W.ValueGroup :=
    fun i => W.valuation (algebraMap E A (P.coeff i)) * W.valuation a ^ i with hf
  have hu : W.valuation a ≠ 0 := by rw [Valuation.ne_zero_iff]; exact ha
  have hsum : ∑ i ∈ s, algebraMap E A (P.coeff i) * a ^ i = 0 := by
    rw [← hP, Polynomial.eval₂_eq_sum_range]
  have hfv : ∀ i, W.valuation (algebraMap E A (P.coeff i) * a ^ i) = f i := by
    intro i; rw [map_mul, map_pow]
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s f ⟨d, Finset.self_mem_range_succ d⟩
  have hfd : f d ≠ 0 := by
    show W.valuation (algebraMap E A (P.coeff d)) * W.valuation a ^ d ≠ 0
    rw [hd, hPm.coeff_natDegree, map_one, map_one, one_mul]
    exact pow_ne_zero _ hu
  have h0 : f i0 ≠ 0 := by
    intro h; apply hfd
    exact le_antisymm (h ▸ hmax d (Finset.self_mem_range_succ d)) zero_le
  have hyp496 : ∃ i ∈ s, i ≠ i0 ∧ f i = f i0 := by
    by_contra hno
    push Not at hno
    have hlt : W.valuation (∑ i ∈ s.erase i0, algebraMap E A (P.coeff i) * a ^ i) <
        W.valuation (algebraMap E A (P.coeff i0) * a ^ i0) := by
      rw [hfv i0]
      apply Valuation.map_sum_lt _ h0
      intro i hi
      rw [hfv]
      exact lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi))
        (hno i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
    have e1 := W.valuation.map_add_eq_of_lt_left hlt
    have hsplit : algebraMap E A (P.coeff i0) * a ^ i0 +
        ∑ i ∈ s.erase i0, algebraMap E A (P.coeff i) * a ^ i =
        ∑ i ∈ s, algebraMap E A (P.coeff i) * a ^ i := Finset.add_sum_erase s (fun i => algebraMap E A (P.coeff i) * a ^ i) hi0
    rw [hsplit, hsum, map_zero, hfv] at e1
    exact h0 e1.symm
  obtain ⟨i, -, hne, heq⟩ := hyp496
  have hc : ∀ j, f j ≠ 0 → P.coeff j ≠ 0 := by
    intro j hj hc0; apply hj
    show W.valuation (algebraMap E A (P.coeff j)) * W.valuation a ^ j = 0
    rw [hc0, map_zero, map_zero, zero_mul]
  have hci : P.coeff i ≠ 0 := hc i (heq ▸ h0)
  have hcj : P.coeff i0 ≠ 0 := hc i0 h0
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨c, hc0, e⟩ := exists_pow_eq_valuation_of_terms_eq W hu hci hcj hl heq
    exact ⟨i0 - i, by omega, c, hc0, e⟩
  · obtain ⟨c, hc0, e⟩ := exists_pow_eq_valuation_of_terms_eq W hu hcj hci hl heq.symm
    exact ⟨i - i0, by omega, c, hc0, e⟩

end G
end PadicSections
