import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.ProductInverse
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ne_zero_of_not_isAlgebraic {f : F} (hf : ¬ IsAlgebraic K f) : f ≠ 0 := by
  rintro rfl; exact hf isAlgebraic_zero

theorem key_functionDegree_eq_deg_poleDiv {g : ℤ} (hU2 : FunctionDegreeEqDegPoleDivisor K F g) (hAC : IsAlgClosed K) (hF : IsFunField K F)
    (hG : IsGenus K F g) (hunif : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hdeg : ∀ V : HPlace K F, V.deg = 1) (hL0 : Module.finrank K (LSp (0 : HDiv K F)) = 1)
    {f : F} (hf : ¬ IsAlgebraic K f) {E : HDiv K F} (hE : IsDivOf K F f E) :
    (functionDegree₂ K F f : ℤ) = (poleDiv E).deg := by
  classical
  obtain ⟨V, hV⟩ := exists_pole_of_not_isAlgebraic hL0 hf
  obtain ⟨t, ht⟩ := hunif V
  have hEV : E V < 0 := by
    by_contra hc
    push_neg at hc
    have h1 : V.1.valuation t ^ (E V) ≤ V.1.valuation t ^ (0 : ℤ) :=
      (zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1).antitone hc
    rw [← hE V t ht, zpow_zero] at h1
    exact absurd hV (not_lt.2 h1)
  have hpv : ∀ W, poleDiv E W = max 0 (-(E W)) := fun W => by simp [poleDiv]
  have hle : ∀ W, (Finsupp.single V (poleDiv E V) : HDiv K F) W ≤ poleDiv E W := by
    intro W
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [hpv W]; exact le_max_left _ _
  have h2 := divisor_deg_mono hle
  rw [divisor_deg_single₇, hdeg V, hpv V] at h2
  have h1 : 1 ≤ (poleDiv E).deg := by
    have : 1 ≤ max 0 (-(E V)) := by omega
    push_cast at h2
    linarith
  exact hU2 hAC hF hG f (poleDiv E) (ne_zero_of_not_isAlgebraic hf) ⟨E, hE, rfl⟩ h1

variable (K F) in
theorem fdegFacts_of_deg_poleDivisor (g : ℤ) (hU2 : FunctionDegreeEqDegPoleDivisor K F g) : ElementDegreeSubadditivity K F g := by
  intro hAC hF hG
  have := hAC
  obtain ⟨-, hunif, hdiv, hL0, -, hdeg, -⟩ := V.CBaseT_base K F hF
  have key := fun {f : F} (hf : ¬ IsAlgebraic K f) {E : HDiv K F} (hE : IsDivOf K F f E) =>
    key_functionDegree_eq_deg_poleDiv hU2 hAC hF hG hunif hdeg hL0 hf hE
  have hpv : ∀ (E : HDiv K F) W, poleDiv E W = max 0 (-(E W)) := fun E W => by simp [poleDiv]
  refine ⟨fun c => functionDegree_eq_zero_of_isAlgebraic₂ hF (isAlgebraic_algebraMap c), fun a b => ?_, fun a b => ?_,
    fun a => fdeg_inv a⟩
  · by_cases hab : IsAlgebraic K (a + b)
    · rw [functionDegree_eq_zero_of_isAlgebraic₂ hF hab]; exact Nat.zero_le _
    by_cases ha : IsAlgebraic K a
    · obtain ⟨c, rfl⟩ := hF.2.2 a ha
      rw [fdeg_algebraMap_add]; exact Nat.le_add_left _ _
    by_cases hb : IsAlgebraic K b
    · obtain ⟨c, rfl⟩ := hF.2.2 b hb
      rw [add_comm, fdeg_algebraMap_add]; exact Nat.le_add_right _ _
    obtain ⟨Ea, hEa⟩ := hdiv a (ne_zero_of_not_isAlgebraic ha)
    obtain ⟨Eb, hEb⟩ := hdiv b (ne_zero_of_not_isAlgebraic hb)
    obtain ⟨E, hE⟩ := hdiv (a + b) (ne_zero_of_not_isAlgebraic hab)
    have hm : (poleDiv E).deg ≤ (poleDiv Ea + poleDiv Eb).deg := by
      apply divisor_deg_mono
      intro W
      obtain ⟨t, ht⟩ := hunif W
      rw [Finsupp.add_apply, hpv, hpv, hpv]
      exact poleOrder_add_le hEa hEb hE W t ht
    rw [divisor_deg_add₁₃, ← key hab hE, ← key ha hEa, ← key hb hEb] at hm
    exact_mod_cast hm
  · by_cases hab : IsAlgebraic K (a * b)
    · rw [functionDegree_eq_zero_of_isAlgebraic₂ hF hab]; exact Nat.zero_le _
    by_cases ha : IsAlgebraic K a
    · obtain ⟨c, rfl⟩ := hF.2.2 a ha
      have hc : c ≠ 0 := by rintro rfl; apply hab; simp [isAlgebraic_zero]
      rw [fdeg_algebraMap_mul c hc]; exact Nat.le_add_left _ _
    by_cases hb : IsAlgebraic K b
    · obtain ⟨c, rfl⟩ := hF.2.2 b hb
      have hc : c ≠ 0 := by rintro rfl; apply hab; simp [isAlgebraic_zero]
      rw [mul_comm, fdeg_algebraMap_mul c hc]; exact Nat.le_add_right _ _
    obtain ⟨Ea, hEa⟩ := hdiv a (ne_zero_of_not_isAlgebraic ha)
    obtain ⟨Eb, hEb⟩ := hdiv b (ne_zero_of_not_isAlgebraic hb)
    obtain ⟨E, hE⟩ := hdiv (a * b) (ne_zero_of_not_isAlgebraic hab)
    have hm : (poleDiv E).deg ≤ (poleDiv Ea + poleDiv Eb).deg := by
      apply divisor_deg_mono
      intro W
      obtain ⟨t, ht⟩ := hunif W
      rw [Finsupp.add_apply, hpv, hpv, hpv]
      exact poleOrder_mul_le₃ hEa hEb hE W t ht
    rw [divisor_deg_add₁₃, ← key hab hE, ← key ha hEa, ← key hb hEb] at hm
    exact_mod_cast hm

end UltralimitFunctionField
end G
end PadicSections
