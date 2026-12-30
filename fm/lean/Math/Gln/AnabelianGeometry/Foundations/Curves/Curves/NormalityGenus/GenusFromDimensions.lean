import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.NonSpecialPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity

noncomputable section

namespace PadicSections
namespace V

open B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem finrank_riemannRochSpace_add_le_add_nat {g : ℤ} (hg : IsGenus K F g) (hd : ∀ V : HPlace K F, V.deg = 1)
    (D : HDiv K F) : ∀ (n : ℕ) (E : HDiv K F), 0 ≤ E → E.deg = n →
    (Module.finrank K (LSp (D + E)) : ℤ) ≤ Module.finrank K (LSp D) + n := by
  have hstep : ∀ E : HDiv K F, 0 ≤ E → E ≠ 0 → ∃ V : HPlace K F,
      0 ≤ E - Finsupp.single V 1 ∧ (E - Finsupp.single V 1).deg = E.deg - 1 := by
    intro E hE hE0
    obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hE0 (Finsupp.ext hc)
    have hV1 : 0 < E V := lt_of_le_of_ne (hE V) (Ne.symm hV)
    refine ⟨V, fun W => ?_, ?_⟩
    · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply]
      rcases eq_or_ne V W with rfl | h
      · rw [Finsupp.single_eq_same]; omega
      · have := hE W
        classical
        rw [Finsupp.single_apply, if_neg h]
        simpa using this
    · rw [divisor_deg_sub₁₅, divisor_deg_single₁₁, hd V]; simp
  intro n
  induction n with
  | zero =>
    intro E hE h0
    by_cases hE0 : E = 0
    · subst hE0; rw [add_zero]; simp
    · obtain ⟨V, h1, h2⟩ := hstep E hE hE0
      have := divisor_deg_nonneg₂ h1
      omega
  | succ n ih =>
    intro E hE h0
    have hE0 : E ≠ 0 := by
      rintro rfl
      simp [HDiv.deg] at h0
      omega
    obtain ⟨V, h1, h2⟩ := hstep E hE hE0
    have h3 := ih _ h1 (by rw [h2, h0]; push_cast; ring)
    have h4 := LocCh_le_succ hg (D + (E - Finsupp.single V 1)) V (hd V)
    rw [add_assoc, sub_add_cancel] at h4
    push_cast
    omega

theorem finrank_riemannRochSpace_add_le_add_deg {g : ℤ} (hg : IsGenus K F g) (hd : ∀ V : HPlace K F, V.deg = 1)
    (D E : HDiv K F) (hE : 0 ≤ E) :
    (Module.finrank K (LSp (D + E)) : ℤ) ≤ Module.finrank K (LSp D) + E.deg := by
  have h0 := divisor_deg_nonneg₂ hE
  have := finrank_riemannRochSpace_add_le_add_nat hg hd D E.deg.toNat E hE (Int.toNat_of_nonneg h0).symm
  rwa [Int.toNat_of_nonneg h0] at this

theorem isGenus_of_finrank_single_eq [IsAlgClosed K] (hF : IsFunField K F) (P : HPlace K F) (g : ℤ) (N : ℕ)
    (h : ∀ k : ℕ, N ≤ k →
      (Module.finrank K (LSp (Finsupp.single P (k : ℤ))) : ℤ) = k + 1 - g) :
    IsGenus K F g := by
  obtain ⟨⟨g0, hg0⟩, hunif, hdiv, -, -, hd, -⟩ := CBaseT_base K F hF
  have hdeg : ∀ k : ℤ, HDiv.deg (Finsupp.single P k) = k := fun k => by
    rw [divisor_deg_single₁₁, hd P]; simp
  suffices hgg : g = g0 by rw [hgg]; exact hg0
  apply le_antisymm
  · have h1 := (hg0.1 (Finsupp.single P (N : ℤ))).2
    rw [hdeg, h N le_rfl] at h1
    linarith
  · obtain ⟨D0, hD0⟩ := hg0.2
    obtain ⟨k, hkN, hk2⟩ : ∃ k : ℕ, N ≤ k ∧ D0.deg + g0 ≤ (k : ℤ) :=
      ⟨N + (D0.deg + g0).toNat, by omega, by omega⟩
    set B : HDiv K F := Finsupp.single P (k : ℤ) - D0 with hBdef
    have hB := (hg0.1 B).2
    rw [hBdef, divisor_deg_sub₁₅, hdeg] at hB
    have hpos : 0 < Module.finrank K (LSp B) := by rw [hBdef]; omega
    obtain ⟨f, hfB, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LSp B) (fun hbot => by
      rw [hbot, finrank_bot] at hpos; exact lt_irrefl _ hpos)
    have hfL : InL B f := (CPMove_mem B f).1 hfB
    obtain ⟨Df, hDf⟩ := hdiv f hf0
    have hle : 0 ≤ Finsupp.single P (k : ℤ) - (D0 - Df) := by
      intro V
      obtain ⟨t, ht⟩ := hunif V
      have h1 := hfL V t ht
      rw [hDf V t ht] at h1
      have ht0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
      rw [zpow_le_zpow_iff_right_of_lt_one₀ ht0 ht.1] at h1
      simp only [hBdef, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      linarith
    have hL1 := finrank_riemannRochSpace_add_le_add_deg hg0 hd (D0 - Df) _ hle
    rw [add_sub_cancel, divisor_deg_sub₁₅, divisor_deg_sub₁₅, hdeg,
      deg_eq_zero_of_isDivOf_of_isGenus hg0 hf0 hDf, ← finrank_riemannRochSpace_eq_sub_principal hg0 hf0 D0 hDf] at hL1
    have h2 := h k hkN
    linarith

end

end V
end PadicSections
