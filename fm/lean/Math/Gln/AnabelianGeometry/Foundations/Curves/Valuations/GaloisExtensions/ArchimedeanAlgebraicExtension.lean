import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanValueGroup


noncomputable section

namespace PadicSections
namespace K
namespace ArchimedeanValueGroup

open Polynomial

section Grp

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem archLt (h : Γ) (h0 : 0 < h) (h1 : h < 1) (k l : ℤ) (hk : h ^ k < 1) :
    ∃ n : ℕ, (h ^ k) ^ n < h ^ l := by
  have hk0 : 0 < k := by
    have : h ^ k < h ^ (0 : ℤ) := by rwa [zpow_zero]
    exact (zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1).1 this
  refine ⟨l.natAbs + 1, ?_⟩
  rw [← zpow_natCast, ← zpow_mul]
  apply zpow_lt_zpow_right_of_lt_one₀ h0 h1
  have e1 : l ≤ (l.natAbs : ℤ) := Int.le_natAbs
  have e2 : ((l.natAbs + 1 : ℕ) : ℤ) = (l.natAbs : ℤ) + 1 := by push_cast; ring
  rw [e2]
  nlinarith

theorem exists_pow_lt_of_zpow_generator (g : Γ) {a b : Γ} (ha : a < 1) (hb : b ≠ 0)
    (ka : ∃ k : ℤ, a = g ^ k) (kb : ∃ l : ℤ, b = g ^ l) : ∃ n : ℕ, a ^ n < b := by
  obtain ⟨k, rfl⟩ := ka
  obtain ⟨l, rfl⟩ := kb
  rcases lt_trichotomy g 1 with hg | hg | hg
  · rcases eq_or_ne g 0 with rfl | hg0
    · refine ⟨1, ?_⟩
      rw [pow_one]
      rcases eq_or_ne k 0 with rfl | hk
      · rw [zpow_zero] at ha; exact absurd ha (lt_irrefl _)
      · rw [zero_zpow k hk]; exact zero_lt_iff.2 hb
    · exact archLt g (zero_lt_iff.2 hg0) hg k l ha
  · subst hg; rw [one_zpow] at ha; exact absurd ha (lt_irrefl _)
  · have hi1 : g⁻¹ < 1 := inv_lt_one_of_one_lt₀ hg
    have hi0 : 0 < g⁻¹ := zero_lt_iff.2 (inv_ne_zero (ne_of_gt (lt_trans zero_lt_one hg)))
    have ek : g ^ k = g⁻¹ ^ (-k) := by rw [inv_zpow', neg_neg]
    have el : g ^ l = g⁻¹ ^ (-l) := by rw [inv_zpow', neg_neg]
    rw [ek] at ha ⊢
    rw [el]
    exact archLt g⁻¹ hi0 hi1 (-k) (-l) ha

end Grp

section Fld

variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem leKey {K : Type} [Field K] (A : ValuationSubring K) (x y : K) (hx : x ≠ 0) :
    A.valuation y ≤ A.valuation x ↔ y / x ∈ A := by
  rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx))]

theorem cmp (V : ValuationSubring F) (W : ValuationSubring M)
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) (a b : F) (hb : b ≠ 0) :
    W.valuation (algebraMap F M a) < W.valuation (algebraMap F M b) ↔
      V.valuation a < V.valuation b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero]
    constructor
    · intro _; exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    · intro _; exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hb))
  rw [← not_le, ← not_le, leKey W _ _ ((_root_.map_ne_zero _).2 ha), leKey V _ _ ha, ← map_div₀, hW]

theorem step (W : ValuationSubring M) (y : M) (hy : y ≠ 0) (c d : F) (hd : d ≠ 0) (i j : ℕ)
    (hij : i ≤ j)
    (h : W.valuation (algebraMap F M c * y ^ i) = W.valuation (algebraMap F M d * y ^ j)) :
    W.valuation y ^ (j - i) = W.valuation (algebraMap F M (c / d)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  have hvy : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hvd : W.valuation (algebraMap F M d) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hd)
  rw [map_mul, map_mul, map_pow, map_pow, pow_add] at h
  rw [map_div₀, map_div₀, eq_div_iff hvd]
  have h' : W.valuation (algebraMap F M c) * W.valuation y ^ i =
      (W.valuation y ^ e * W.valuation (algebraMap F M d)) * W.valuation y ^ i := by
    rw [h]; ac_rfl
  exact (mul_right_cancel₀ (pow_ne_zero _ hvy) h').symm

end Fld

section Main

variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem tors [Algebra.IsAlgebraic F M] (W : ValuationSubring M) {y : M} (hy : y ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : F, W.valuation y ^ m = W.valuation (algebraMap F M c) := by
  classical
  by_contra H
  push Not at H
  have hint : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hmon : (minpoly F y).Monic := minpoly.monic hint
  set p := minpoly F y with hp
  set n := p.natDegree with hn
  let f : ℕ → M := fun i => algebraMap F M (p.coeff i) * y ^ i
  have hsum : ∑ i ∈ Finset.range (n + 1), f i = 0 := by
    have h0 := minpoly.aeval F y
    rw [aeval_eq_sum_range] at h0
    simpa [f, Algebra.smul_def] using h0
  have hvy : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hfn : W.valuation (f n) ≠ 0 := by
    have : p.coeff n = 1 := hmon.coeff_natDegree
    simp only [f, this, map_one, one_mul, map_pow]
    exact pow_ne_zero _ hvy
  obtain ⟨k, hk, hmax⟩ := (Finset.range (n + 1)).exists_max_image (fun i => W.valuation (f i))
    ⟨n, Finset.self_mem_range_succ n⟩
  have hfk : W.valuation (f k) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hfn) (hmax n (Finset.self_mem_range_succ n)))
  have hcoef : ∀ i, W.valuation (f i) ≠ 0 → p.coeff i ≠ 0 := by
    intro i hi h0
    apply hi
    simp [f, h0]
  have hlt : ∀ i ∈ Finset.range (n + 1) \ {k}, W.valuation (f i) < W.valuation (f k) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine lt_of_le_of_ne (hmax i hi.1) fun heq => ?_
    have hci : p.coeff i ≠ 0 := hcoef i (by rw [heq]; exact hfk)
    have hck : p.coeff k ≠ 0 := hcoef k hfk
    rcases lt_or_gt_of_ne hi.2 with h | h
    · exact H (k - i) (by omega) (p.coeff i / p.coeff k)
        (step W y hy (p.coeff i) (p.coeff k) hck i k h.le heq)
    · exact H (i - k) (by omega) (p.coeff k / p.coeff i)
        (step W y hy (p.coeff k) (p.coeff i) hci k i h.le heq.symm)
  have hv := Valuation.map_sum_eq_of_lt W.valuation hk hlt
  rw [hsum, map_zero] at hv
  exact hfk hv.symm

theorem arch [Algebra.IsAlgebraic F M] (V : ValuationSubring F) (W : ValuationSubring M)
    (hW : ∀ a : F, algebraMap F M a ∈ W ↔ a ∈ V) (t : F)
    (ht : ∀ a : F, a ≠ 0 → ∃ k : ℤ, V.valuation a = V.valuation t ^ k) :
    PadicSections.K.ArchimedeanValuationEventually.Arch W.ValueGroup := by
  intro a b ha hb
  obtain ⟨x, rfl⟩ := W.valuation_surjective a
  obtain ⟨y, rfl⟩ := W.valuation_surjective b
  have hy : y ≠ 0 := by rintro rfl; exact hb (map_zero _)
  by_cases hb1 : 1 ≤ W.valuation y
  · exact ⟨1, by rw [pow_one]; exact lt_of_lt_of_le ha hb1⟩
  push Not at hb1
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, by rw [pow_one, map_zero]; exact zero_lt_iff.2 hb⟩
  obtain ⟨m, hm, c, hc⟩ := tors (F := F) W hx
  obtain ⟨m', hm', d, hd⟩ := tors (F := F) W hy
  have hvx : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hc; exact pow_ne_zero _ hvx hc
  have hd0 : d ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hd; exact pow_ne_zero _ hb hd
  have hcW : W.valuation (algebraMap F M c) < W.valuation (algebraMap F M 1) := by
    rw [map_one, map_one, ← hc]; exact pow_lt_one₀ zero_le ha hm.ne'
  have hcV : V.valuation c < 1 := by
    have := (cmp V W hW c 1 one_ne_zero).1 hcW
    rwa [map_one] at this
  have hdV : V.valuation d ≠ 0 := (Valuation.ne_zero_iff _).2 hd0
  obtain ⟨n, hn⟩ := PadicSections.K.ArchimedeanValueGroup.exists_pow_lt_of_zpow_generator (V.valuation t) hcV hdV (ht c hc0) (ht d hd0)
  have hnW : W.valuation (algebraMap F M (c ^ n)) < W.valuation (algebraMap F M d) :=
    (cmp V W hW (c ^ n) d hd0).2 (by rw [map_pow]; exact hn)
  rw [map_pow, map_pow, ← hc, ← hd, ← pow_mul] at hnW
  exact ⟨m * n, lt_of_lt_of_le hnW (pow_le_of_le_one zero_le hb1.le hm'.ne')⟩

end Main

end ArchimedeanValueGroup
end K
end PadicSections

end
