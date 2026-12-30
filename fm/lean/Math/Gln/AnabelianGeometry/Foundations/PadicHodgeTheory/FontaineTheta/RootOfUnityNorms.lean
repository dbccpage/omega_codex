import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace LtL_P2_A

theorem sum_bd {l : ℕ} [Fact l.Prime] (s : Finset ℕ) (f : ℕ → ℂ_[l]) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem nl (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [Padic.norm_p] at h
  have e : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rwa [e] at h

theorem norm_prime_padicComplex_lt_one₇ (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 := by
  rw [nl]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem norm_prime_padicComplex_pos (l : ℕ) [Fact l.Prime] : 0 < ‖(l : ℂ_[l])‖ := by
  rw [nl]; have := (Fact.out : l.Prime).pos; positivity

theorem nat_norm_le {l : ℕ} [Fact l.Prime] (n : ℕ) : ‖(n : ℂ_[l])‖ ≤ 1 := by
  exact IsUltrametricDist.norm_natCast_le_one ℂ_[l] n

theorem choose_norm {l : ℕ} [Fact l.Prime] (j : ℕ) (h1 : 0 < j) (h2 : j < l) :
    ‖((Nat.choose l j : ℕ) : ℂ_[l])‖ ≤ ‖(l : ℂ_[l])‖ := by
  obtain ⟨c, hc⟩ := (Fact.out : l.Prime).dvd_choose_self (by omega) h2
  rw [hc, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nat_norm_le c)

theorem geo_id {R : Type} [CommRing R] (y : R) (l : ℕ) :
    y * ∑ j ∈ Finset.range l, (Nat.choose l (j + 1) : R) * y ^ j = (1 + y) ^ l - 1 := by
  rw [add_comm, add_pow, Finset.sum_range_succ', Finset.mul_sum]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem norm_one_of_pow {l : ℕ} [Fact l.Prime] (ζ : ℂ_[l]) (n : ℕ) (hn : 0 < n) (h : ζ ^ n = 1) : ‖ζ‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp this

theorem sub_one_le {l : ℕ} [Fact l.Prime] (ζ : ℂ_[l]) (h : ‖ζ‖ = 1) : ‖ζ - 1‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  simp [h]

theorem zeta_s {l : ℕ} [Fact l.Prime] (ζ : ℂ_[l]) (h1 : ζ ^ l = 1) (h2 : ζ ≠ 1) :
    ‖ζ - 1‖ ^ (l - 1) = ‖(l : ℂ_[l])‖ := by
  have hl2 := (Fact.out : l.Prime).two_le
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l - 2, by omega⟩
  set y := ζ - 1 with hy
  have hy0 : y ≠ 0 := sub_ne_zero.mpr h2
  have hζn := norm_one_of_pow ζ (n + 2) (by omega) h1
  have hs1 : ‖y‖ ≤ 1 := sub_one_le ζ hζn
  have hS : ∑ j ∈ Finset.range (n + 2), (Nat.choose (n + 2) (j + 1) : ℂ_[n + 2]) * y ^ j = 0 := by
    have e := geo_id y (n + 2)
    rw [hy, add_sub_cancel, h1, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left hy0
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hS
  simp only [Nat.choose_self, Nat.cast_one, one_mul, zero_add, Nat.choose_one_right, pow_zero, mul_one] at hS
  set M := ∑ j ∈ Finset.range n, (Nat.choose (n + 2) (j + 1 + 1) : ℂ_[n + 2]) * y ^ (j + 1) with hM
  have hMb : ‖M‖ ≤ ‖((n + 2 : ℕ) : ℂ_[n + 2])‖ * ‖y‖ := by
    refine sum_bd _ _ _ (by positivity) fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [norm_mul, norm_pow]
    refine mul_le_mul (choose_norm (j + 1 + 1) (by omega) (by omega)) ?_ (by positivity) (norm_nonneg _)
    calc ‖y‖ ^ (j + 1) = ‖y‖ ^ j * ‖y‖ := pow_succ _ _
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hs1) (norm_nonneg _)
      _ = ‖y‖ := one_mul _
  have hyl : y ^ (n + 1) = -(((n + 2 : ℕ) : ℂ_[n + 2]) + M) := by
    rw [eq_neg_iff_add_eq_zero, ← hS]; push_cast; ring
  have hL := norm_prime_padicComplex_lt_one₇ (n + 2)
  have hLp := norm_prime_padicComplex_pos (n + 2)
  have hup : ‖y‖ ^ (n + 1) ≤ ‖((n + 2 : ℕ) : ℂ_[n + 2])‖ := by
    rw [← norm_pow, hyl, norm_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (hMb.trans ?_))
    exact mul_le_of_le_one_right (norm_nonneg _) hs1
  have hslt : ‖y‖ < 1 := by
    by_contra hc
    push Not at hc
    have : 1 ≤ ‖y‖ ^ (n + 1) := one_le_pow₀ hc
    linarith
  have hMlt : ‖M‖ < ‖((n + 2 : ℕ) : ℂ_[n + 2])‖ :=
    lt_of_le_of_lt hMb (mul_lt_of_lt_one_right hLp hslt)
  show ‖y‖ ^ (n + 2 - 1) = _
  rw [show n + 2 - 1 = n + 1 by omega, ← norm_pow, hyl, norm_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hMlt), max_eq_left hMlt.le]

theorem zeta_r {l : ℕ} [Fact l.Prime] (ζ ζ₂ : ℂ_[l]) (h1 : ζ ^ l = 1) (h2 : ζ ≠ 1) (h3 : ζ₂ ^ l = ζ) :
    ‖(l : ℂ_[l])‖ ≤ ‖ζ₂ - 1‖ ^ (l * (l - 1)) ∧ ‖(l : ℂ_[l])‖ < ‖ζ₂ - 1‖ := by
  have hl1 := (Fact.out : l.Prime).one_lt
  set L := ‖(l : ℂ_[l])‖ with hLd
  have hL := norm_prime_padicComplex_lt_one₇ l
  have hLp := norm_prime_padicComplex_pos l
  have hζ₂n : ‖ζ₂‖ = 1 := norm_one_of_pow ζ₂ (l * l) (by positivity) (by rw [pow_mul, h3, h1])
  have hζn : ‖ζ‖ = 1 := norm_one_of_pow ζ l (by omega) h1
  set y := ζ₂ - 1 with hy
  set r := ‖y‖ with hr
  have hr1 : r ≤ 1 := sub_one_le ζ₂ hζ₂n
  have hs1 : ‖ζ - 1‖ ≤ 1 := sub_one_le ζ hζn
  have hsL := zeta_s ζ h1 h2
  let f : ℕ → ℂ_[l] := fun j => (Nat.choose l (j + 1) : ℂ_[l]) * y ^ (j + 1)
  have hid : ζ - 1 = ∑ j ∈ Finset.range l, f j := by
    have e := geo_id y l
    rw [hy, add_sub_cancel, h3, Finset.mul_sum] at e
    rw [← e]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f]; ring
  have e2 := Finset.sum_range_succ f (l - 1)
  rw [Nat.sub_add_cancel hl1.le] at e2
  have hfl : f (l - 1) = y ^ l := by
    simp only [f]; rw [Nat.sub_add_cancel hl1.le, Nat.choose_self, Nat.cast_one, one_mul]
  have hrest : ‖∑ j ∈ Finset.range (l - 1), f j‖ ≤ L * r := by
    refine sum_bd _ _ _ (by positivity) fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    simp only [f]
    rw [norm_mul, norm_pow]
    refine mul_le_mul (choose_norm (j + 1) (by omega) (by omega)) ?_ (by positivity) (norm_nonneg _)
    calc r ^ (j + 1) = r ^ j * r := pow_succ _ _
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hr1) (norm_nonneg _)
      _ = r := one_mul _
  have hsmax : ‖ζ - 1‖ ≤ max (r ^ l) (L * r) := by
    rw [hid, e2, hfl, add_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (by rw [norm_pow]) hrest)
  have hsr : ‖ζ - 1‖ ≤ r ^ l := by
    by_contra hc
    push Not at hc
    have hs' : ‖ζ - 1‖ ≤ L * r := by
      rcases le_total (r ^ l) (L * r) with h | h
      · rwa [max_eq_right h] at hsmax
      · rw [max_eq_left h] at hsmax; linarith
    have hps : ‖ζ - 1‖ ^ (l - 1) ≤ ‖ζ - 1‖ := pow_le_of_le_one (norm_nonneg _) hs1 (by omega)
    have hr1' : 1 ≤ r := by
      by_contra hr'
      push Not at hr'
      have : L * r < L := mul_lt_of_lt_one_right hLp hr'
      linarith
    have hr_1 : r = 1 := le_antisymm hr1 hr1'
    rw [hr_1, one_pow] at hc
    linarith
  have hfirst : L ≤ r ^ (l * (l - 1)) := by
    rw [hLd, ← hsL, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hsr _
  refine ⟨hfirst, ?_⟩
  by_contra hc
  push Not at hc
  have h2le : 2 ≤ l * (l - 1) := by
    have : 1 ≤ l - 1 := by omega
    nlinarith
  have a1 : r ^ (l * (l - 1)) ≤ r ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hr1 h2le
  have a2 : r ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  have a3 : L ^ 2 < L := by nlinarith
  linarith
end LtL_P2_A
end PadicSections.G.LocalCurveModels
