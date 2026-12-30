import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.DiscretenessStatements
import Gln.AnabelianGeometry.Foundations.Valuations.DiscreteExtension.TwoDominantTerms
import Gln.AnabelianGeometry.Foundations.Valuations.DiscreteExtension.CyclicValueGroup
import Gln.AnabelianGeometry.Foundations.Valuations.DiscreteExtension.DegreeBound

namespace PadicSections
namespace G

theorem parameterAfterFiniteAdjoin_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : ParameterAfterFiniteAdjoin p ka E A := by
  intro hS W hW s t0 ht0 hlt0 hdisc0
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  obtain ⟨D, hD1, hdeg⟩ := exists_uniform_degree_bound_constantsAdjoin p E A s
  have hkey : ∀ x ∈ ConstantsAdjoinFinset p E A s, x ≠ 0 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ D ∧
      ∃ a ∈ ConstantsAdjoinFinset p E A ∅, ∃ b ∈ ConstantsAdjoinFinset p E A ∅, a ≠ 0 ∧ b ≠ 0 ∧
        W.valuation x ^ m * W.valuation b = W.valuation a := by
    intro x hx hx0
    obtain ⟨f, hf0, hfx, hfD, hfc⟩ := hdeg x hx
    obtain ⟨i, j, hij, hjd, hci, hcj, heq⟩ := exists_two_terms_valuation_eq_of_eval_eq_zero W.valuation f hf0 x hx0 hfx
    refine ⟨j - i, by omega, by omega, f.coeff i, hfc i, f.coeff j, hfc j, hci, hcj, ?_⟩
    have hvx : W.valuation x ^ i ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx0)
    have hj : W.valuation x ^ j = W.valuation x ^ i * W.valuation x ^ (j - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hj] at heq
    apply mul_left_cancel₀ hvx
    rw [mul_comm (W.valuation x ^ i) (W.valuation (f.coeff i)), heq]
    ac_rfl
  by_cases hz : W.valuation t0 = 0
  · have hone : ∀ a ∈ ConstantsAdjoinFinset p E A ∅, a ≠ 0 → W.valuation a = 1 := by
      intro a ha ha0
      obtain ⟨n, hn⟩ := hdisc0 a ha ha0
      have hne : W.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
      rw [hz] at hn
      by_cases hn0 : n = 0
      · rw [hn, hn0, zpow_zero]
      · rw [zero_zpow n hn0] at hn; exact absurd hn hne
    refine ⟨0, IntermediateField.zero_mem _, by rw [map_zero]; exact zero_lt_one, ?_⟩
    intro x hx hx0
    refine ⟨0, ?_⟩
    rw [zpow_zero]
    obtain ⟨m, hm1, -, a, ha, b, hb, ha0, hb0, hab⟩ := hkey x hx hx0
    rw [hone a ha ha0, hone b hb hb0, mul_one, ← one_pow m] at hab
    exact valueGroup_pow_left_injective₂ (by omega) hab
  · have hsub : ∀ y ∈ ConstantsAdjoinFinset p E A ∅, y ∈ ConstantsAdjoinFinset p E A s := by
      intro y hy
      exact IntermediateField.adjoin.mono E _ _ (Set.union_subset_union_right _ (by simp)) hy
    obtain ⟨τ, ⟨x0, hx0K, hx00, rfl⟩, hτ1, hτ⟩ := exists_generator_of_pow_eq_zpow
      (fun g => ∃ x ∈ ConstantsAdjoinFinset p E A s, x ≠ 0 ∧ W.valuation x = g)
      (by
        rintro _ _ ⟨x, hx, hx0, rfl⟩ ⟨y, hy, hy0, rfl⟩
        exact ⟨x * y, IntermediateField.mul_mem _ hx hy, mul_ne_zero hx0 hy0, map_mul _ _ _⟩)
      (by
        rintro _ ⟨x, hx, hx0, rfl⟩
        exact ⟨x⁻¹, IntermediateField.inv_mem _ hx, inv_ne_zero hx0, map_inv₀ _ _⟩)
      (by
        rintro _ ⟨x, hx, hx0, rfl⟩
        exact (Valuation.ne_zero_iff _).2 hx0)
      (W.valuation t0)
      ⟨t0, hsub t0 ht0, fun h => hz (by rw [h, map_zero]), rfl⟩ hlt0 (Nat.factorial D)
      (Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero D))
      (by
        rintro _ ⟨x, hx, hx0, rfl⟩
        obtain ⟨m, hm1, hmD, a, ha, b, hb, ha0, hb0, hab⟩ := hkey x hx hx0
        obtain ⟨na, hna⟩ := hdisc0 a ha ha0
        obtain ⟨nb, hnb⟩ := hdisc0 b hb hb0
        obtain ⟨r, hr⟩ := Nat.dvd_factorial (by omega : 0 < m) hmD
        have hvb : W.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
        have hxm : W.valuation x ^ m = W.valuation t0 ^ (na - nb) := by
          rw [zpow_sub₀ hz, ← hna, ← hnb, eq_div_iff hvb, hab]
        refine ⟨(na - nb) * r, ?_⟩
        rw [hr, pow_mul, hxm, zpow_mul, zpow_natCast])
    exact ⟨x0, hx0K, hτ1, fun x hx hx0 => hτ _ ⟨x, hx, hx0, rfl⟩⟩

end G
end PadicSections
