import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceSeparation

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA4

open PadicSections.B PadicSections.H.YFixQuotA3

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem sep_many (hU : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) (V : HPlace K F)
    (T : Finset (HPlace K F)) (hT : V ∉ T) :
    ∃ u : F, V.1.valuation u < 1 ∧ ∀ W ∈ T, 1 < W.1.valuation u := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨t, ht⟩ := hU V
    exact ⟨t, ht.1, fun W hW => absurd hW (Finset.notMem_empty W)⟩
  | insert W T hWT ih =>
    have hVW : V ≠ W := fun e => hT (e ▸ Finset.mem_insert_self V T)
    obtain ⟨y, hyV, hyT⟩ := ih (fun h => hT (Finset.mem_insert_of_mem h))
    obtain ⟨z, hzV, hzW⟩ := sep hU hD hVW
    by_cases hyW : 1 < W.1.valuation y
    · refine ⟨y, hyV, fun W' hW' => ?_⟩
      rcases Finset.mem_insert.1 hW' with rfl | h
      · exact hyW
      · exact hyT W' h
    rw [not_lt] at hyW
    have hy0 : ∀ W' ∈ T, y ≠ 0 := fun W' hW' h0 => by
      have := hyT W' hW'; rw [h0, map_zero] at this; exact absurd this (not_lt.2 zero_le)
    obtain ⟨R, hR⟩ := uniform T (fun W' r => 1 < W'.1.valuation z → W'.1.valuation y <
      W'.1.valuation z ^ r) (fun W' hW' => by
        by_cases hz1 : 1 < W'.1.valuation z
        · obtain ⟨t', ht'⟩ := hU W'
          obtain ⟨R, hR⟩ := arch_big hD ht' (hy0 W' hW') hz1
          exact ⟨R, fun r hr _ => hR r hr⟩
        · exact ⟨0, fun r _ h => absurd h hz1⟩)
    set r := max R 1 with hr
    have hr1 : r ≠ 0 := by omega
    refine ⟨y + z ^ r, ?_, fun W' hW' => ?_⟩
    · have hzr : V.1.valuation (z ^ r) < 1 := by
        rw [map_pow]; exact pow_lt_one₀ zero_le hzV hr1
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hyV hzr)
    · have hzr : ∀ W'' : HPlace K F, 1 < W''.1.valuation z → 1 < W''.1.valuation (z ^ r) :=
        fun W'' h => by rw [map_pow]; exact one_lt_pow₀ h hr1
      rcases Finset.mem_insert.1 hW' with rfl | h
      · rw [Valuation.map_add_eq_of_lt_right _ (lt_of_le_of_lt hyW (hzr _ hzW))]
        exact hzr _ hzW
      · by_cases hz1 : 1 < W'.1.valuation z
        · have hlt : W'.1.valuation y < W'.1.valuation (z ^ r) := by
            rw [map_pow]; exact hR r (le_max_left _ _) W' h hz1
          rw [Valuation.map_add_eq_of_lt_right _ hlt]
          exact lt_trans (hyT W' h) hlt
        · rw [not_lt] at hz1
          have hlt : W'.1.valuation (z ^ r) < W'.1.valuation y := by
            rw [map_pow]; exact lt_of_le_of_lt (pow_le_one₀ zero_le hz1) (hyT W' h)
          rw [Valuation.map_add_eq_of_lt_left _ hlt]
          exact hyT W' h

theorem approx (hU : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) (Q : HPlace K F)
    (S : Finset (HPlace K F)) (hQ : Q ∉ S) :
    ∃ u : F, u ≠ 0 ∧ ∃ D : HDiv K F, IsDivOf K F u D ∧ D Q = 1 ∧ ∀ W ∈ S, D W = 0 := by
  obtain ⟨a, haQ, haS⟩ := sep_many hU hD Q S hQ
  obtain ⟨t, ht⟩ := hU Q
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero Q ht (by rw [h, map_zero])
  obtain ⟨R, hR⟩ := uniform S (fun W r => W.1.valuation t < W.1.valuation a ^ r)
    (fun W hW => by
      obtain ⟨t', ht'⟩ := hU W
      exact arch_big hD ht' ht0 (haS W hW))
  have hr1 : max R 1 ≠ 0 := by omega
  have hbQ : Q.1.valuation (a ^ max R 1) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le haQ hr1
  have hbS : ∀ W ∈ S, 1 < W.1.valuation (a ^ max R 1) := fun W hW => by
    rw [map_pow]; exact one_lt_pow₀ (haS W hW) hr1
  have hbS' : ∀ W ∈ S, W.1.valuation t < W.1.valuation (a ^ max R 1) := fun W hW => by
    rw [map_pow]; exact hR _ (le_max_left _ _) W hW
  have h1Q : Q.1.valuation (1 + a ^ max R 1) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hbQ), map_one]
  have h1S : ∀ W ∈ S, W.1.valuation (1 + a ^ max R 1) = W.1.valuation (a ^ max R 1) :=
    fun W hW => Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hbS W hW)
  have hfQ : Q.1.valuation (t / (1 + a ^ max R 1)) = Q.1.valuation t := by
    rw [map_div₀, h1Q, div_one]
  have hgQ : Q.1.valuation ((a ^ max R 1 / (1 + a ^ max R 1)) ^ 2) <
      Q.1.valuation (t / (1 + a ^ max R 1)) := by
    rw [hfQ, map_pow, map_div₀, h1Q, div_one]
    have hb_le : Q.1.valuation (a ^ max R 1) ≤ Q.1.valuation t := ht.2 _ hbQ
    calc Q.1.valuation (a ^ max R 1) ^ 2 ≤ Q.1.valuation t ^ 2 := pow_le_pow_left₀ zero_le hb_le 2
      _ < Q.1.valuation t := by rw [sq]; exact mul_lt_of_lt_one_left (val_pos ht) ht.1
  have huQ : Q.1.valuation (t / (1 + a ^ max R 1) + (a ^ max R 1 / (1 + a ^ max R 1)) ^ 2) =
      Q.1.valuation t := by
    rw [Valuation.map_add_eq_of_lt_left _ hgQ, hfQ]
  have huS : ∀ W ∈ S, W.1.valuation
      (t / (1 + a ^ max R 1) + (a ^ max R 1 / (1 + a ^ max R 1)) ^ 2) = 1 := by
    intro W hW
    have hb0 : W.1.valuation (a ^ max R 1) ≠ 0 := ne_of_gt (lt_trans zero_lt_one (hbS W hW))
    have hgW : W.1.valuation ((a ^ max R 1 / (1 + a ^ max R 1)) ^ 2) = 1 := by
      rw [map_pow, map_div₀, h1S W hW, div_self hb0, one_pow]
    have hfW : W.1.valuation (t / (1 + a ^ max R 1)) <
        W.1.valuation ((a ^ max R 1 / (1 + a ^ max R 1)) ^ 2) := by
      rw [hgW, map_div₀, h1S W hW]
      exact (div_lt_one₀ (lt_trans zero_lt_one (hbS W hW))).2 (hbS' W hW)
    rw [Valuation.map_add_eq_of_lt_right _ hfW, hgW]
  have hu0 : t / (1 + a ^ max R 1) + (a ^ max R 1 / (1 + a ^ max R 1)) ^ 2 ≠ 0 := by
    intro h
    have := huQ
    rw [h, map_zero] at this
    exact Voc_unif_ne_zero Q ht this.symm
  obtain ⟨D, hDu⟩ := hD _ hu0
  refine ⟨_, hu0, D, hDu, ?_, fun W hW => ?_⟩
  · have e : Q.1.valuation t ^ (1 : ℤ) = Q.1.valuation t ^ D Q := by
      rw [zpow_one, ← hDu Q t ht, huQ]
    exact (PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj Q ht e).symm
  · obtain ⟨t', ht'⟩ := hU W
    exact PadicSections.H.YFixQuotA2.ord_zero_of_val ht' hDu (huS W hW)

end YFixQuotA4
end H
end PadicSections
