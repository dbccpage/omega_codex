import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.Statement
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.ClassInvariance
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.CharacterDifferences

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

section Gen

variable {F : Type} [Field F] (v : Valuation F NNReal)

theorem valuation_sub_lt_one_trans {a b c : F} (h1 : v (a - b) < 1) (h2 : v (b - c) < 1) : v (a - c) < 1 := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]
  exact lt_of_le_of_lt (v.map_add _ _) (max_lt h1 h2)

theorem valuation_sub_lt_one_symm {a b : F} (h : v (a - b) < 1) : v (b - a) < 1 := by
  rwa [Valuation.map_sub_swap]

theorem valuation_pow_sub_pow_lt_one₁₀ {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a - b) < 1) (n : ℕ) :
    v (a ^ n - b ^ n) < 1 := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one₀ (pow_le_one₀ (by positivity) ha) (by positivity) (pow_le_one₀ (by positivity) hb)
  calc _ ≤ 1 * v (a - b) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ < 1 := by rw [one_mul]; exact h

theorem valuation_mul_sub_one_lt_one₄ {a b : F} (ha : v a ≤ 1) (h1 : v (a - 1) < 1) (h2 : v (b - 1) < 1) :
    v (a * b - 1) < 1 := by
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ h1)
  rw [map_mul]
  calc v a * v (b - 1) ≤ 1 * v (b - 1) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ < 1 := by rw [one_mul]; exact h2

theorem valuation_pow_sub_one_lt_one_of_unit {u : F} (hu : v u = 1) {k d : ℕ} (h : v (u ^ (k + d) - u ^ k) < 1) :
    v (u ^ d - 1) < 1 := by
  have e : u ^ (k + d) - u ^ k = u ^ k * (u ^ d - 1) := by ring
  rwa [e, map_mul, map_pow, hu, one_pow, one_mul] at h

theorem valuation_pow_sub_one_lt_one_of_dvd {a : F} (ha : v a ≤ 1) {d N : ℕ} (h : v (a ^ d - 1) < 1) (hd : d ∣ N) :
    v (a ^ N - 1) < 1 := by
  obtain ⟨k, rfl⟩ := hd
  have h2 := valuation_pow_sub_pow_lt_one₁₀ v (by rw [map_pow]; exact pow_le_one₀ (by positivity) ha) (by simp) h k
  rwa [one_pow, ← pow_mul] at h2

theorem sum_neg_one_pow_sub_card_eq_zero {r : ℕ} (hr : 0 < r) :
    ∑ S : Finset (Fin r), (-1 : F) ^ (r - S.card) = 0 := by
  have e1 := diffSum_holds F F r (fun _ => 0) (fun _ => 1) 0
  have e2 := diffChar_holds F F r (fun _ => 0) (1 : AddChar F F) 0
  have e3 : (fun y => (1 : AddChar F F) y) = fun _ => (1 : F) := funext fun _ => AddChar.one_apply _
  rw [e3] at e2
  rw [e2] at e1
  simp only [mul_one] at e1
  rw [← e1]
  simp [Finset.prod_const, zero_pow hr.ne']

end Gen

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_single_eq_mul_deg₂ (x : B.HPlace ka K) (k : ℤ) :
    B.HDiv.deg (Finsupp.single x k : B.HDiv ka K) = k * x.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem isDivOf_dvF_and_nonneg_of_mem_LSp (hb : FunctionFieldBasicProperties ka K) {E : B.HDiv ka K} {σ : K} (hσ : σ ∈ B.LSp E) (h0 : σ ≠ 0) :
    B.IsDivOf ka K σ (dvF ka σ) ∧ 0 ≤ dvF ka σ + E := by
  obtain ⟨D, hD⟩ := hb.2.2.2.2.1 σ h0
  rw [dvF_eq_of_isDivOf_of_baseP hb hD]
  refine ⟨hD, Finsupp.le_def.2 fun V => ?_⟩
  obtain ⟨t, ht⟩ := hb.1 V
  have h1 := mem_LSp_iff_inL₂.1 hσ V t ht
  rw [hD V t ht] at h1
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1).1 h1
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem sum_ne_zero_of_linearIndependent {M : Type} [AddCommGroup M] [Module ka M] {r : ℕ} {h : Fin r → M}
    (hl : LinearIndependent ka h) (S : Finset (Fin r)) (hS : S.Nonempty) : ∑ i ∈ S, h i ≠ 0 := by
  intro hz
  obtain ⟨i, hi⟩ := hS
  have h1 := Fintype.linearIndependent_iff.1 hl (fun j => if j ∈ S then 1 else 0)
    (by simp [ite_smul, Finset.sum_ite_mem, hz]) i
  simp [hi] at h1

end FunctionFieldLFunctionRoots
end G
end PadicSections
