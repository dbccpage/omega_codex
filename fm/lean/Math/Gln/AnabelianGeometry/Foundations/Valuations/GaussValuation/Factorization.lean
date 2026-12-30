import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ResidueData

namespace PadicSections.G.HR

namespace residueMapData

variable {K L F : Type} [Field K] [Field L] [Field F] (D : residueMapData K L)

theorem zpow_mem' (x : K) (hx : x ∈ D.S) (h : D.Φ x ≠ 0) :
    ∀ j : ℤ, x ^ j ∈ D.S ∧ D.Φ (x ^ j) = D.Φ x ^ j := by
  have hn : ∀ n : ℕ, x ^ n ∈ D.S ∧ D.Φ (x ^ n) = D.Φ x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact D.S.one_mem, by rw [pow_zero, pow_zero, D.map_one]⟩
    | succ n ih =>
      exact ⟨by rw [pow_succ]; exact D.S.mul_mem ih.1 hx, by
        rw [pow_succ, pow_succ, D.map_mul _ ih.1 _ hx, ih.2]⟩
  intro j
  rcases j with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hn n
  · rw [zpow_negSucc, zpow_negSucc]
    have h1 := hn (n + 1)
    have h2 : D.Φ (x ^ (n + 1)) ≠ 0 := by rw [h1.2]; exact pow_ne_zero _ h
    exact ⟨D.inv_mem _ h1.1 h2, by rw [D.map_inv' _ h1.1 h2, h1.2]⟩

theorem factor (W : residueMapData L F) (P : K → Prop) (π : K) (hπ : π ∈ D.S) (hπ0 : D.Φ π ≠ 0)
    (hW : ∀ w : L, w ≠ 0 → ∃ i : ℤ, ∃ w' ∈ W.S, W.Φ w' ≠ 0 ∧ w = D.Φ π ^ i * w')
    (hD : ∀ h : K, h ≠ 0 → ∃ c, P c ∧ ∃ u ∈ D.S, D.Φ u ≠ 0 ∧ h = c * u) :
    ∀ h : K, h ≠ 0 → ∃ c, P c ∧ ∃ i : ℤ, ∃ u ∈ (D.comp W).S, (D.comp W).Φ u ≠ 0 ∧
      h = c * π ^ i * u := by
  intro h hh
  obtain ⟨c, hc, u0, hu0, hu0Φ, rfl⟩ := hD h hh
  obtain ⟨i, w', hw', hw'Φ, hw⟩ := hW _ hu0Φ
  have hz := D.zpow_mem' π hπ hπ0 (-i)
  have hπne : π ≠ 0 := D.ne_zero_of π hπ0
  have key : D.Φ (u0 * π ^ (-i)) = w' := by
    rw [D.map_mul _ hu0 _ hz.1, hz.2, hw, zpow_neg, mul_comm (D.Φ π ^ i) w', mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero i hπ0), mul_one]
  refine ⟨c, hc, i, u0 * π ^ (-i), ⟨D.S.mul_mem hu0 hz.1, by rw [key]; exact hw'⟩, ?_, ?_⟩
  · show W.Φ (D.Φ (u0 * π ^ (-i))) ≠ 0
    rw [key]; exact hw'Φ
  · rw [zpow_neg, mul_assoc c, mul_comm (π ^ i), mul_assoc u0,
      inv_mul_cancel₀ (zpow_ne_zero i hπne), mul_one]

end residueMapData

end PadicSections.G.HR
