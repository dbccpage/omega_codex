import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem valueCosetsBoundUnconditional_holds (q : ℕ) : ValueCosetsBoundUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF V a ha0 ha1 hfd m y hy hcl
  classical
  have hva0 : V.1.valuation a ≠ 0 := (Valuation.ne_zero_iff V.1.valuation).mpr ha0
  have hconst : ∀ c : k, c ≠ 0 → V.1.valuation (algebraMap k F c) = 1 := by
    intro c hc
    have h1 := (V.1.valuation_le_one_iff _).mpr (V.2.1 c)
    have h2 := (V.1.valuation_le_one_iff _).mpr (V.2.1 c⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hne : V.1.valuation (algebraMap k F c) ≠ 0 :=
      (Valuation.ne_zero_iff V.1.valuation).mpr (by simpa using hc)
    refine le_antisymm h1 ?_
    calc (1 : V.1.ValueGroup) = V.1.valuation (algebraMap k F c) *
          (V.1.valuation (algebraMap k F c))⁻¹ := (mul_inv_cancel₀ hne).symm
      _ ≤ V.1.valuation (algebraMap k F c) * 1 := mul_le_mul_right h2 _
      _ = _ := mul_one _
  have hterm : ∀ c : k, c ≠ 0 → ∀ i : ℕ, V.1.valuation (c • a ^ i) = V.1.valuation a ^ i := by
    intro c hc i
    rw [Algebra.smul_def, map_mul, hconst c hc, one_mul, map_pow]
  have hpos : (0 : V.1.ValueGroup) < V.1.valuation a := lt_of_le_of_ne zero_le (Ne.symm hva0)
  have hpoly : ∀ p : Polynomial k, p ≠ 0 →
      V.1.valuation (Polynomial.aeval a p) = V.1.valuation a ^ p.natTrailingDegree := by
    intro p hp
    have htc : p.coeff p.natTrailingDegree ≠ 0 := by
      simpa [Polynomial.trailingCoeff] using (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp)
    rw [Polynomial.aeval_eq_sum_range, Valuation.map_sum_eq_of_lt (j := p.natTrailingDegree) _
      (by simp only [Finset.mem_range]; exact Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree p)),
      hterm _ htc]
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    rw [hterm _ htc]
    by_cases hc : p.coeff i = 0
    · rw [hc, zero_smul, map_zero]; exact pow_pos hpos _
    · rw [hterm _ hc]
      exact pow_lt_pow_right_of_lt_one₀ hpos ha1
        (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero hc) (Ne.symm hi.2))
  have hK : ∀ φ : IntermediateField.adjoin k {a}, φ ≠ 0 →
      ∃ n : ℤ, V.1.valuation (φ : F) = V.1.valuation a ^ n := by
    intro φ hφ
    have hφ' : (φ : F) ≠ 0 := fun h0 => hφ (Subtype.ext h0)
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (φ : F)).mp φ.2
    have hs : Polynomial.aeval a s ≠ 0 := by
      intro h0; rw [h0, div_zero] at hrs; exact hφ' hrs
    have hr : Polynomial.aeval a r ≠ 0 := by
      intro h0; rw [h0, zero_div] at hrs; exact hφ' hrs
    have hr0 : r ≠ 0 := fun h => hr (by simp [h])
    have hs0 : s ≠ 0 := fun h => hs (by simp [h])
    refine ⟨(r.natTrailingDegree : ℤ) - s.natTrailingDegree, ?_⟩
    rw [hrs, map_div₀, hpoly r hr0, hpoly s hs0, zpow_sub₀ hva0, zpow_natCast, zpow_natCast]
  have hli : LinearIndependent (IntermediateField.adjoin k {a}) y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    let s := Finset.univ.filter (fun i => g i ≠ 0)
    have hsne : s.Nonempty := ⟨i0, by simp [s, hi0]⟩
    obtain ⟨j, hjs, hjmax⟩ := s.exists_max_image (fun i => V.1.valuation ((g i : F) * y i)) hsne
    have hgj : g j ≠ 0 := (Finset.mem_filter.mp hjs).2
    have hvj : V.1.valuation ((g j : F) * y j) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero ((Valuation.ne_zero_iff V.1.valuation).mpr (fun h0 => hgj (Subtype.ext h0)))
        ((Valuation.ne_zero_iff V.1.valuation).mpr (hy j))
    have e : ∀ i, g i • y i = (g i : F) * y i := fun i => rfl
    have hsum : V.1.valuation (∑ i, g i • y i) = V.1.valuation ((g j : F) * y j) := by
      simp_rw [e]
      apply Valuation.map_sum_eq_of_lt _ (Finset.mem_univ j)
      intro i hi
      have hij : i ≠ j := by simpa using hi
      by_cases hgi : g i = 0
      · rw [hgi]; simp only [ZeroMemClass.coe_zero, zero_mul, map_zero]
        exact lt_of_le_of_ne zero_le (Ne.symm hvj)
      · have hle := hjmax i (by simp [s, hgi])
        refine lt_of_le_of_ne hle ?_
        intro heq
        obtain ⟨ni, hni⟩ := hK (g i) hgi
        obtain ⟨nj, hnj⟩ := hK (g j) hgj
        rw [map_mul, map_mul, hni, hnj] at heq
        apply hcl i j hij (nj - ni)
        rw [zpow_sub₀ hva0, ← mul_div_assoc, eq_div_iff (zpow_ne_zero _ hva0),
          mul_comm (V.1.valuation (y i)), mul_comm (V.1.valuation (y j))]
        exact heq
    rw [hg, map_zero] at hsum
    exact hvj hsum.symm
  have := hli.fintype_card_le_finrank
  simpa using this

end Z
end PadicSections
