import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Main

namespace PadicSections
namespace G
open B

theorem valuation_pow_sub_pow_le₂ {R Γ : Type*} [Field R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {a b : R} (ha : v a ≤ 1) (hb : v b ≤ 1) (m : ℕ) :
    v (a ^ m - b ^ m) ≤ v (a - b) := by
  rw [← geom_sum₂_mul, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine v.map_sum_le (fun i _ => ?_)
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem exists_valuation_pow_sub_le_succ_newton {F : Type} [Field F] (V : ValuationSubring F) {n : ℕ}
    (hnv : V.valuation (n : F) = 1) {u d γ t : F} (hd : V.valuation d = 1)
    (hγd : V.valuation (γ - d) < 1) (ht : V.valuation t < 1) {N : ℕ} (hN : 1 ≤ N)
    (hγu : V.valuation (γ ^ n - u) ≤ V.valuation t ^ N) :
    ∃ γ' : F, V.valuation (γ' - d) < 1 ∧ V.valuation (γ' ^ n - u) ≤ V.valuation t ^ (N + 1) := by
  have hγ1 : V.valuation γ = 1 := by
    have : γ = d + (γ - d) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact hγd), hd]
  have hγ0 : γ ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hγ1; exact zero_ne_one hγ1
  set P := γ ^ n - u with hP
  set Dn : F := (n : F) * γ ^ (n - 1) with hDn
  have hDv : V.valuation Dn = 1 := by rw [hDn, map_mul, map_pow, hγ1, hnv, one_pow, one_mul]
  have hD0 : Dn ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hDv; exact zero_ne_one hDv
  set h := P / Dn with hh
  have hhv : V.valuation h = V.valuation P := by rw [hh, map_div₀, hDv, div_one]
  have htN : V.valuation t ^ N ≤ V.valuation t := by
    simpa using pow_le_pow_right_of_le_one' ht.le hN
  have hh1 : V.valuation h < 1 := by rw [hhv]; exact lt_of_le_of_lt (hγu.trans htN) ht
  have hγV : γ ∈ V := (V.valuation_le_one_iff γ).1 hγ1.le
  have hhV : -h ∈ V := (V.valuation_le_one_iff _).1 (by rw [Valuation.map_neg]; exact hh1.le)
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion (Polynomial.X ^ n : Polynomial V) ⟨γ, hγV⟩ ⟨-h, hhV⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C] at hq
  have hq' := congrArg Subtype.val hq
  push_cast at hq'
  refine ⟨γ - h, ?_, ?_⟩
  · have : γ - h - d = (γ - d) - h := by ring
    rw [this]
    exact lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt hγd hh1)
  · have hDh : Dn * h = P := by rw [hh, mul_div_cancel₀ _ hD0]
    have key : (γ - h) ^ n - u = (q : F) * h ^ 2 := by
      rw [sub_eq_add_neg γ h, hq']
      have : (n : F) * γ ^ (n - 1) * -h = -P := by rw [← hDh, hDn]; ring
      rw [this, show P = γ ^ n - u from rfl]
      ring
    rw [key, map_mul, map_pow, hhv]
    have hqv : V.valuation (q : F) ≤ 1 := (V.valuation_le_one_iff _).2 q.2
    calc V.valuation (q : F) * V.valuation P ^ 2 ≤ V.valuation P ^ 2 :=
          mul_le_of_le_one_left' hqv
      _ ≤ (V.valuation t ^ N) ^ 2 := pow_le_pow_left₀ zero_le hγu 2
      _ ≤ V.valuation t ^ (N + 1) := by
          rw [← pow_mul]
          exact pow_le_pow_right_of_le_one' ht.le (by omega)

theorem exists_valuation_pow_sub_le_pow {F : Type} [Field F] (V : ValuationSubring F) {n : ℕ}
    (hnv : V.valuation (n : F) = 1) {u d t : F} (hd : V.valuation d = 1)
    (ht : V.valuation t < 1) (hb : V.valuation (d ^ n - u) ≤ V.valuation t) :
    ∀ N : ℕ, 1 ≤ N → ∃ γ : F, V.valuation (γ - d) < 1 ∧
      V.valuation (γ ^ n - u) ≤ V.valuation t ^ N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact ⟨d, by rw [sub_self, Valuation.map_zero]; exact zero_lt_one, by rwa [pow_one]⟩
  | succ N hN ih =>
    obtain ⟨γ, h1, h2⟩ := ih
    exact exists_valuation_pow_sub_le_succ_newton V hnv hd h1 ht hN h2

theorem valuation_sub_eq_valuation_pow_sub_pow {E : Type} [Field E] (W : ValuationSubring E) {n : ℕ} (hn : 1 ≤ n)
    (hnv : W.valuation (n : E) = 1) {d γ y : E} (hd : W.valuation d = 1)
    (hγd : W.valuation (γ - d) < 1) (hyd : W.valuation (y - d) < 1) :
    W.valuation (γ - y) = W.valuation (γ ^ n - y ^ n) := by
  have hint : ∀ z : E, W.valuation (z - d) < 1 → W.valuation z ≤ 1 := fun z hz => by
    have : z = d + (z - d) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact hz), hd]
  have hd1 : W.valuation d ≤ 1 := hd.le
  have hpow : ∀ (z : E) (m : ℕ), W.valuation (z - d) < 1 → W.valuation (z ^ m - d ^ m) < 1 :=
    fun z m hz => lt_of_le_of_lt (valuation_pow_sub_pow_le₂ _ (hint z hz) hd1 m) hz
  rw [← geom_sum₂_mul, map_mul]
  set S := ∑ i ∈ Finset.range n, γ ^ i * y ^ (n - 1 - i) with hS
  have hS1 : W.valuation (S - (n : E) * d ^ (n - 1)) < 1 := by
    have : S - (n : E) * d ^ (n - 1) =
        ∑ i ∈ Finset.range n, (γ ^ i * y ^ (n - 1 - i) - d ^ i * d ^ (n - 1 - i)) := by
      rw [Finset.sum_sub_distrib, hS]
      congr 1
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [← pow_add, Nat.add_sub_cancel' (by have := Finset.mem_range.1 hi; omega)])]
      simp
    rw [this]
    refine W.valuation.map_sum_lt one_ne_zero (fun i _ => ?_)
    have : γ ^ i * y ^ (n - 1 - i) - d ^ i * d ^ (n - 1 - i) =
        γ ^ i * (y ^ (n - 1 - i) - d ^ (n - 1 - i)) + d ^ (n - 1 - i) * (γ ^ i - d ^ i) := by ring
    rw [this]
    refine lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' (hint γ hγd) _))
        (hpow y _ hyd)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hd1 _))
        (hpow γ _ hγd)
  have hnd : W.valuation ((n : E) * d ^ (n - 1)) = 1 := by
    rw [map_mul, map_pow, hd, hnv, one_pow, one_mul]
  have hSv : W.valuation S = 1 := by
    have : S = (n : E) * d ^ (n - 1) + (S - (n : E) * d ^ (n - 1)) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hnd]; exact hS1), hnd]
  rw [hSv, one_mul]

theorem valuation_sum_mul_pow_eq_of_close {E : Type} [Field E] (W : ValuationSubring E) {n : ℕ} {y γ s : E}
    (c : ℕ → E) (hy : W.valuation y ≤ 1) (hγ : W.valuation γ ≤ 1)
    (hs : s = ∑ i ∈ Finset.range n, c i * y ^ i)
    (hs0 : s ≠ 0)
    (hb : ∀ i ∈ Finset.range n, W.valuation (c i) * W.valuation (y - γ) < W.valuation s) :
    W.valuation (∑ i ∈ Finset.range n, c i * γ ^ i) = W.valuation s := by
  have hsv : W.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have he : s - ∑ i ∈ Finset.range n, c i * γ ^ i =
      ∑ i ∈ Finset.range n, c i * (y ^ i - γ ^ i) := by
    rw [hs, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hd : W.valuation (s - ∑ i ∈ Finset.range n, c i * γ ^ i) < W.valuation s := by
    rw [he]
    refine W.valuation.map_sum_lt hsv (fun i hi => ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (valuation_pow_sub_pow_le₂ _ hy hγ i)) (hb i hi)
  have : ∑ i ∈ Finset.range n, c i * γ ^ i = s + -(s - ∑ i ∈ Finset.range n, c i * γ ^ i) := by
    ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact hd)]

end G
end PadicSections
