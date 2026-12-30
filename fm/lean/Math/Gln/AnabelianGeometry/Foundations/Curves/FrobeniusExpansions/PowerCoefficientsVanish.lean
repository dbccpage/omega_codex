import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.PowerShift

noncomputable section

namespace PadicSections
namespace G
namespace TwistValuationPowers
open PadicSections.B PadicSections.O PadicSections.G.TwistSeriesSums PadicSections.G.SeriesFrobeniusShift

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem powIff {V : HPlace k F} {T : F} (hT : IsUnif V T) (m n : ℕ) :
    V.1.valuation T ^ n ≤ V.1.valuation T ^ m ↔ m ≤ n := by
  have h0 : 0 < V.1.valuation T := zero_lt_iff.2 (Voc_unif_ne_zero V hT)
  rw [← zpow_natCast, ← zpow_natCast, zpow_le_zpow_iff_right_of_lt_one₀ h0 hT.1]
  exact Int.ofNat_le

theorem valuation_const_eq_one (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := vc V c
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := vc V _
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem ppow (p : ℕ) [hp : Fact p.Prime] [CharP F p] [IsAlgClosed k] {V : HPlace k F} {T y : F}
    {e : ℕ → k} (hT : IsUnif V T) (hy : IsSer V T (y ^ p) e) : ∀ i, i % p ≠ 0 → e i = 0 := by
  have hp0 : 0 < p := hp.out.pos
  choose ρ hρ using fun m => IsAlgClosed.exists_pow_nat_eq (e (p * m)) hp0
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  by_contra hei
  have hir : p * (i / p) + i % p = i := Nat.div_add_mod i p
  have hrp : i % p < p := Nat.mod_lt i hp0
  have hr0 : 0 < i % p := Nat.pos_of_ne_zero hi
  set q := i / p
  set r := i % p
  have hiN : i + 1 ≤ p * (q + 1) := by rw [Nat.mul_succ]; linarith
  set h : F := ∑ m ∈ Finset.range (q + 1), algebraMap k F (ρ m) * T ^ m
  have hps := psum (F := F) p 0 hp0 ρ T (q + 1)
  rw [Nat.add_zero, pow_zero, mul_one] at hps
  set ε : ℕ → k := fun i' => if i' % p = 0 then ρ (i' / p) ^ p else 0
  have hε : ∀ i', ε i' = if i' % p = 0 then e i' else 0 := by
    intro i'
    simp only [ε]
    split_ifs with h0
    · rw [hρ, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]
    · rfl
  set δ : ℕ → k := fun i' => e i' - ε i'
  have hδlt : ∀ i' < i, δ i' = 0 := by
    intro i' hi'
    simp only [δ, hε]
    split_ifs with h0
    · exact sub_self _
    · rw [ih i' hi' h0, sub_zero]
  have hδi : δ i = e i := by
    have hi' : i % p ≠ 0 := hi
    simp only [δ, hε]; rw [if_neg hi', sub_zero]
  set M := p * (q + 1)
  have hiM : i ∈ Finset.range M := Finset.mem_range.2 (by omega)
  have hsplit : y ^ p - h ^ p = algebraMap k F (e i) * T ^ i +
      ((y ^ p - ∑ i' ∈ Finset.range M, algebraMap k F (e i') * T ^ i') +
        ∑ i' ∈ (Finset.range M).erase i, algebraMap k F (δ i') * T ^ i') := by
    have h1 : ∑ i' ∈ Finset.range M, algebraMap k F (δ i') * T ^ i' =
        ∑ i' ∈ Finset.range M, algebraMap k F (e i') * T ^ i' - h ^ p := by
      rw [← hps, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i' _ => ?_
      simp only [δ, map_sub, sub_mul]; rfl
    rw [← hδi, add_comm (y ^ p - _), ← add_assoc,
      Finset.add_sum_erase (Finset.range M) (fun i' => algebraMap k F (δ i') * T ^ i') hiM, h1]
    ring
  have hvT1 : V.1.valuation T ≤ 1 := hT.1.le
  have hlt : V.1.valuation T ^ (i + 1) < V.1.valuation T ^ i :=
    lt_of_not_ge fun hc => by have := (powIff hT (i + 1) i).1 hc; omega
  have hR : V.1.valuation ((y ^ p - ∑ i' ∈ Finset.range M, algebraMap k F (e i') * T ^ i') +
        ∑ i' ∈ (Finset.range M).erase i, algebraMap k F (δ i') * T ^ i') ≤
      V.1.valuation T ^ (i + 1) := by
    refine (V.1.valuation.map_add _ _).trans (max_le ((hy M).trans
      (pow_le_pow_right_of_le_one' hvT1 hiN)) ?_)
    refine V.1.valuation.map_sum_le fun i' hi' => ?_
    obtain ⟨hne, hi'M⟩ := Finset.mem_erase.1 hi'
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · rw [hδlt i' hl, map_zero, zero_mul, map_zero]; exact zero_le
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' (vc V _)).trans (pow_le_pow_right_of_le_one' hvT1 hl)
  have hmain : V.1.valuation (algebraMap k F (e i) * T ^ i) = V.1.valuation T ^ i := by
    rw [map_mul, valuation_const_eq_one V hei, one_mul, map_pow]
  have hD : V.1.valuation (y - h) ^ p = V.1.valuation T ^ i := by
    rw [← map_pow, sub_pow_char, hsplit, Valuation.map_add_eq_of_lt_left _ (by
      rw [hmain]; exact lt_of_le_of_lt hR hlt), hmain]
  by_cases hc : V.1.valuation (y - h) < V.1.valuation T ^ q
  · have hT0 : T ≠ 0 := fun h0 => Voc_unif_ne_zero V hT (by rw [h0, map_zero])
    have hTq : T ^ q ≠ 0 := pow_ne_zero _ hT0
    set z : F := (y - h) * (T ^ q)⁻¹
    have hz : z * T ^ q = y - h := by simp only [z]; rw [mul_assoc, inv_mul_cancel₀ hTq, mul_one]
    have hvz : V.1.valuation z * V.1.valuation T ^ q = V.1.valuation (y - h) := by
      rw [← map_pow, ← map_mul, hz]
    have hz1 : V.1.valuation z < 1 := by
      by_contra hz1
      push Not at hz1
      have := le_mul_of_one_le_left' (a := V.1.valuation T ^ q) hz1
      rw [hvz] at this
      exact absurd hc (not_lt.2 this)
    have hzT := hT.2 z hz1
    have hle : V.1.valuation (y - h) ≤ V.1.valuation T ^ (q + 1) := by
      rw [← hvz, pow_succ']; exact mul_le_mul' hzT le_rfl
    have h2 : V.1.valuation T ^ i ≤ V.1.valuation T ^ ((q + 1) * p) := by
      rw [← hD, pow_mul]; exact pow_le_pow_left' hle p
    have := (powIff hT ((q + 1) * p) i).1 h2
    nlinarith
  · push Not at hc
    have h2 : V.1.valuation T ^ (q * p) ≤ V.1.valuation T ^ i := by
      rw [← hD, pow_mul]; exact pow_le_pow_left' hc p
    have := (powIff hT i (q * p)).1 h2
    nlinarith

end TwistValuationPowers
end G
end PadicSections
