import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoxPrinciple.ZerosPoles
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace PowerDifferenceZeroBound

open B UltralimitFunctionField

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem pole_sum_le (hF : IsFunField k F) {Y : F} (hY : Y ≠ 0) {E : HDiv k F} (hE : IsDivOf k F Y E) :
    E.sum (fun _ n => max 0 (-n)) ≤ (functionDegree₂ k F Y : ℤ) := by
  obtain ⟨⟨g, hg⟩, -, -, -, -, hdeg, -⟩ := V.CBaseT_base k F hF
  have hP : (poleDiv E).deg = E.sum (fun _ n => max 0 (-n)) := by
    unfold HDiv.deg poleDiv
    rw [Finsupp.sum_mapRange_index (fun V => by simp)]
    refine Finsupp.sum_congr fun V _ => ?_
    rw [hdeg V]; simp
  rw [← hP]
  by_cases h1 : 1 ≤ (poleDiv E).deg
  · have := fdeg_eq_deg_poleDivisor k F g (inferInstance) hF hg Y (poleDiv E) hY ⟨E, hE, rfl⟩ h1
    rw [← this]; rfl
  · have : (0 : ℤ) ≤ functionDegree₂ k F Y := Nat.cast_nonneg _
    omega


theorem pt_bound {V : HPlace k F} {t : F} (ht : IsUnif V t) {A₁ A₂ A₃ G : F} {E₁ E₂ E₃ EG : HDiv k F}
    (h1 : IsDivOf k F A₁ E₁) (h2 : IsDivOf k F A₂ E₂) (h3 : IsDivOf k F A₃ E₃) (hG : IsDivOf k F G EG)
    (N n₁ n₂ n₃ : ℕ) (hn₁ : n₁ ≤ N) (hn₂ : n₂ ≤ N) (hn₃ : n₃ ≤ N)
    (hGe : G = A₁ ^ n₁ - A₂ ^ n₂ * A₃ ^ n₃) :
    max 0 (-EG V) ≤ (N : ℤ) * (max 0 (-E₁ V) + max 0 (-E₂ V) + max 0 (-E₃ V)) := by
  have ht0 := Voc_unif_ne_zero V ht
  set M : ℤ := (N : ℤ) * (max 0 (-E₁ V) + max 0 (-E₂ V) + max 0 (-E₃ V)) with hM
  have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hN1 : (n₁ : ℤ) ≤ N := by exact_mod_cast hn₁
  have hN2 : (n₂ : ℤ) ≤ N := by exact_mod_cast hn₂
  have hN3 : (n₃ : ℤ) ≤ N := by exact_mod_cast hn₃
  have hp1 : 0 ≤ max 0 (-E₁ V) := le_max_left _ _
  have hp2 : 0 ≤ max 0 (-E₂ V) := le_max_left _ _
  have hp3 : 0 ≤ max 0 (-E₃ V) := le_max_left _ _
  have hq1 : -E₁ V ≤ max 0 (-E₁ V) := le_max_right _ _
  have hq2 : -E₂ V ≤ max 0 (-E₂ V) := le_max_right _ _
  have hq3 : -E₃ V ≤ max 0 (-E₃ V) := le_max_right _ _
  have hc1 : -M ≤ (n₁ : ℤ) * E₁ V := by
    have : (n₁ : ℤ) * (-E₁ V) ≤ N * max 0 (-E₁ V) := by
      calc (n₁ : ℤ) * (-E₁ V) ≤ n₁ * max 0 (-E₁ V) := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg _)
        _ ≤ N * max 0 (-E₁ V) := mul_le_mul_of_nonneg_right hN1 hp1
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) N) hp2, mul_nonneg (Nat.cast_nonneg (α := ℤ) N) hp3]
  have hc2 : -M ≤ (n₂ : ℤ) * E₂ V + (n₃ : ℤ) * E₃ V := by
    have a2 : (n₂ : ℤ) * (-E₂ V) ≤ N * max 0 (-E₂ V) := by
      calc (n₂ : ℤ) * (-E₂ V) ≤ n₂ * max 0 (-E₂ V) := mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg _)
        _ ≤ N * max 0 (-E₂ V) := mul_le_mul_of_nonneg_right hN2 hp2
    have a3 : (n₃ : ℤ) * (-E₃ V) ≤ N * max 0 (-E₃ V) := by
      calc (n₃ : ℤ) * (-E₃ V) ≤ n₃ * max 0 (-E₃ V) := mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg _)
        _ ≤ N * max 0 (-E₃ V) := mul_le_mul_of_nonneg_right hN3 hp3
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) N) hp1]
  have v1 : V.1.valuation (A₁ ^ n₁) ≤ V.1.valuation t ^ (-M) := by
    rw [map_pow, h1 V t ht, ← zpow_natCast, ← zpow_mul, mul_comm]
    exact NrDirB.zpow_le_of_le ht0 ht.1 hc1
  have v2 : V.1.valuation (A₂ ^ n₂ * A₃ ^ n₃) ≤ V.1.valuation t ^ (-M) := by
    rw [map_mul, map_pow, map_pow, h2 V t ht, h3 V t ht, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ ht0, mul_comm _ (n₂ : ℤ), mul_comm _ (n₃ : ℤ)]
    exact NrDirB.zpow_le_of_le ht0 ht.1 hc2
  have vG : V.1.valuation G ≤ V.1.valuation t ^ (-M) := by
    rw [hGe]
    exact (Valuation.map_sub _ _ _).trans (max_le v1 v2)
  rw [hG V t ht] at vG
  have : -M ≤ EG V := by
    by_contra hlt
    exact absurd vG (not_le.2 (NrDirB.zpow_lt_of_lt ht0 ht.1 (by omega)))
  exact max_le hM0 (by omega)

theorem card_le (hF : IsFunField k F) {A₁ A₂ A₃ : F} (h₁ : A₁ ≠ 0) (h₂ : A₂ ≠ 0) (h₃ : A₃ ≠ 0)
    (N n₁ n₂ n₃ : ℕ) (hn₁ : n₁ ≤ N) (hn₂ : n₂ ≤ N) (hn₃ : n₃ ≤ N)
    (hG0 : A₁ ^ n₁ - A₂ ^ n₂ * A₃ ^ n₃ ≠ 0) (X : Finset (HPlace k F))
    (hX : ∀ x ∈ X, x.1.valuation (A₁ ^ n₁ - A₂ ^ n₂ * A₃ ^ n₃) < 1) :
    (X.card : ℤ) ≤ (N : ℤ) * (functionDegree₂ k F A₁ + functionDegree₂ k F A₂ + functionDegree₂ k F A₃) := by
  classical
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨E₁, hE₁⟩ := hdiv A₁ h₁
  obtain ⟨E₂, hE₂⟩ := hdiv A₂ h₂
  obtain ⟨E₃, hE₃⟩ := hdiv A₃ h₃
  obtain ⟨EG, hEG⟩ := hdiv _ hG0
  have hc := NrDirB.card_le_poles hF hG0 hEG X hX
  have s1 := pole_sum_le hF h₁ hE₁
  have s2 := pole_sum_le hF h₂ hE₂
  have s3 := pole_sum_le hF h₃ hE₃
  let S := EG.support ∪ E₁.support ∪ E₂.support ∪ E₃.support
  have e : ∀ E : HDiv k F, E.support ⊆ S → E.sum (fun _ n => max 0 (-n)) = ∑ V ∈ S, max 0 (-E V) :=
    fun E hS => Finsupp.sum_of_support_subset E hS _ (fun _ _ => by simp)
  rw [e EG (by intro x hx; simp [S, hx])] at hc
  rw [e E₁ (by intro x hx; simp [S, hx])] at s1
  rw [e E₂ (by intro x hx; simp [S, hx])] at s2
  rw [e E₃ (by intro x hx; simp [S, hx])] at s3
  have hpt : ∑ V ∈ S, max 0 (-EG V) ≤
      ∑ V ∈ S, (N : ℤ) * (max 0 (-E₁ V) + max 0 (-E₂ V) + max 0 (-E₃ V)) := by
    refine Finset.sum_le_sum fun V _ => ?_
    obtain ⟨t, ht⟩ := hu V
    exact pt_bound ht hE₁ hE₂ hE₃ hEG N n₁ n₂ n₃ hn₁ hn₂ hn₃ rfl
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hpt
  have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1 s2) s3) hN
  linarith

end PowerDifferenceZeroBound
end G
end PadicSections
