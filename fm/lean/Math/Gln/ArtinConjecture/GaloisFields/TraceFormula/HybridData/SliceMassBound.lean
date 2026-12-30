import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
set_option autoImplicit false
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_exp7

theorem card_ind {ι : Type} (E : Set ι) (hE : E.Finite) (c : ℝ≥0∞) :
    ∑' t, E.indicator (fun _ => c) t = (E.ncard : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := hE.toFinset) (fun b hb => Set.indicator_of_notMem (by simpa using hb) _)]
  rw [Finset.sum_congr rfl (fun b hb => Set.indicator_of_mem (hE.mem_toFinset.1 hb) _)]
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hE]

theorem geom_term (A K o s : ℝ) (k : ℕ) :
    A * ((2:ℝ) ^ (k + 1)) ^ o * (K * ((2:ℝ) ^ k) ^ (-s)) = A * K * (2:ℝ) ^ o * ((2:ℝ) ^ (o - s)) ^ k := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have e1 : ((2:ℝ) ^ (k + 1)) ^ o = ((2:ℝ) ^ o) ^ (k + 1) := by
    rw [← Real.rpow_natCast_mul h2, ← Real.rpow_mul_natCast h2, mul_comm]
  have e2 : ((2:ℝ) ^ k) ^ (-s) = ((2:ℝ) ^ (-s)) ^ k := by
    rw [← Real.rpow_natCast_mul h2, ← Real.rpow_mul_natCast h2, mul_comm]
  have e3 : (2:ℝ) ^ (o - s) = (2:ℝ) ^ o * (2:ℝ) ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
  rw [e1, e2, e3, mul_pow, pow_succ]; ring

theorem sum_fin {ι : Type} (Q : ι → ℝ) (Zs : Set ι) (m : ι → ℝ≥0∞) (hm0 : ∀ t ∉ Zs, m t = 0) (hfin : ∀ t, m t ≠ ⊤)
    (A o K s : ℝ) (ho : 0 ≤ o) (hs : o < s) (hK : 0 ≤ K)
    (hcount : ∀ x ≥ (1:ℝ), {t | t ∈ Zs ∧ Q t ≤ x}.Finite ∧ (({t | t ∈ Zs ∧ Q t ≤ x}.ncard : ℝ)) ≤ A * x ^ o)
    (hb : ∀ t ∈ Zs, 1 < Q t → m t ≤ ENNReal.ofReal (K * Q t ^ (-s))) : ∑' t, m t < ⊤ := by
  set E : ℕ → Set ι := fun j => {t | t ∈ Zs ∧ Q t ≤ 2 ^ j} with hEdef
  have hE : ∀ j, (E j).Finite ∧ ((E j).ncard : ℝ) ≤ A * ((2:ℝ) ^ j) ^ o := fun j => by
    have := hcount ((2:ℝ) ^ j) (one_le_pow₀ one_le_two)
    exact this
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (K * ((2:ℝ) ^ k) ^ (-s)) with hc
  have hpt : ∀ t, m t ≤ (E 0).indicator m t + ∑' k : ℕ, (E (k + 1)).indicator (fun _ => c k) t := by
    intro t
    by_cases hZ : t ∈ Zs
    · by_cases hQ : Q t ≤ 1
      · have : t ∈ E 0 := ⟨hZ, by simpa using hQ⟩
        rw [Set.indicator_of_mem this]; exact le_self_add
      · push Not at hQ
        obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hQ.le (one_lt_two : (1:ℝ) < 2)
        have hmem : t ∈ E (k + 1) := ⟨hZ, hk2.le⟩
        calc m t ≤ ENNReal.ofReal (K * Q t ^ (-s)) := hb t hZ hQ
          _ ≤ c k := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (pow_pos two_pos k) hk1 (by linarith)) hK)
          _ = (E (k + 1)).indicator (fun _ => c k) t := (Set.indicator_of_mem hmem (fun _ => c k)).symm
          _ ≤ ∑' k' : ℕ, (E (k' + 1)).indicator (fun _ => c k') t :=
                ENNReal.le_tsum (f := fun k' => (E (k' + 1)).indicator (fun _ => c k') t) k
          _ ≤ _ := le_add_self
    · rw [hm0 t hZ]; exact bot_le
  have part1 : ∑' t, (E 0).indicator m t < ⊤ := by
    rw [tsum_eq_sum (s := (hE 0).1.toFinset) (fun b hb => Set.indicator_of_notMem (by simpa using hb) _)]
    exact lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 fun t _ =>
      ne_top_of_le_ne_top (hfin t) (Set.indicator_le_self _ _ t))
  set a : ℕ → ℝ := fun k => A * K * (2:ℝ) ^ o * ((2:ℝ) ^ (o - s)) ^ k with ha
  have hρ0 : 0 ≤ (2:ℝ) ^ (o - s) := by positivity
  have hρ1 : (2:ℝ) ^ (o - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hterm : ∀ k, ∑' t, (E (k + 1)).indicator (fun _ => c k) t ≤ ENNReal.ofReal (a k) := by
    intro k
    have hn0 : (0:ℝ) ≤ ((E (k + 1)).ncard : ℝ) := Nat.cast_nonneg _
    rw [card_ind _ (hE (k + 1)).1, ← ENNReal.ofReal_natCast]
    show ENNReal.ofReal _ * ENNReal.ofReal (K * ((2:ℝ) ^ k) ^ (-s)) ≤ ENNReal.ofReal (A * K * 2 ^ o * (2 ^ (o - s)) ^ k)
    rw [← geom_term A K o s k, ← ENNReal.ofReal_mul hn0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hE (k + 1)).2 (by positivity))
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hE 0).2
    have hA : 0 ≤ A := by
      have h1 : ((2:ℝ) ^ (0:ℕ)) ^ o = 1 := by simp
      rw [h1, mul_one] at this; exact (Nat.cast_nonneg _).trans this
    positivity
  have hsum : Summable a := (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have part2 : ∑' k : ℕ, ∑' t, (E (k + 1)).indicator (fun _ => c k) t < ⊤ :=
    lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) (by rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsum]; exact ENNReal.ofReal_lt_top)
  calc ∑' t, m t ≤ ∑' t, ((E 0).indicator m t + ∑' k : ℕ, (E (k + 1)).indicator (fun _ => c k) t) := ENNReal.tsum_le_tsum hpt
    _ = ∑' t, (E 0).indicator m t + ∑' k : ℕ, ∑' t, (E (k + 1)).indicator (fun _ => c k) t := by
        rw [ENNReal.tsum_add, ENNReal.tsum_comm]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨part1, part2⟩
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
theorem real_bound (Csl B Cm O' M Q : ℝ) (Lv L' : ℕ) (hLv : 0 < Lv) (hL' : 0 < L') (hQ : 1 < Q)
    (hL'le : (L' : ℝ) ≤ Csl * ((Lv : ℝ) * max 1 Q) ^ O') :
    Cm * (L' : ℝ) ^ Cm * max (Csl * B * ((Lv : ℝ) * max 1 Q) ^ O' * Q ^ (-M)) 0 ≤
      (|Cm| * (max 1 |Csl|) ^ |Cm| * |Csl| * |B| * (Lv : ℝ) ^ (|O'| * (|Cm| + 1))) * Q ^ (-(M - |O'| * (|Cm| + 1))) := by
  rw [max_eq_right hQ.le] at hL'le ⊢
  set X : ℝ := (Lv : ℝ) * Q with hX
  have hLv1 : (1:ℝ) ≤ Lv := by exact_mod_cast hLv
  have hX1 : 1 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  set o := |O'|
  set c := |Cm|
  set A0 := max 1 |Csl|
  have ho : 0 ≤ o := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hA0 : 1 ≤ A0 := le_max_left _ _
  have hXO : X ^ O' ≤ X ^ o := Real.rpow_le_rpow_of_exponent_le hX1 (le_abs_self _)
  have hXO0 : 0 ≤ X ^ O' := by positivity
  have hL1 : (1:ℝ) ≤ L' := by exact_mod_cast hL'
  have h2 : (L' : ℝ) ≤ A0 * X ^ o := by
    calc (L' : ℝ) ≤ Csl * X ^ O' := hL'le
      _ ≤ |Csl| * X ^ O' := mul_le_mul_of_nonneg_right (le_abs_self _) hXO0
      _ ≤ A0 * X ^ o := mul_le_mul (le_max_right _ _) hXO hXO0 (by linarith)
  have h4 : (L' : ℝ) ^ Cm ≤ A0 ^ c * X ^ (o * c) := by
    calc (L' : ℝ) ^ Cm ≤ (L' : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
      _ ≤ (A0 * X ^ o) ^ c := Real.rpow_le_rpow (by linarith) h2 hc
      _ = A0 ^ c * X ^ (o * c) := by rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hX0.le]
  have h5 : Cm * (L' : ℝ) ^ Cm ≤ c * (A0 ^ c * X ^ (o * c)) := by
    calc Cm * (L' : ℝ) ^ Cm ≤ c * (L' : ℝ) ^ Cm := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ c * (A0 ^ c * X ^ (o * c)) := mul_le_mul_of_nonneg_left h4 hc
  have hQM : 0 ≤ Q ^ (-M) := by positivity
  have h6 : max (Csl * B * X ^ O' * Q ^ (-M)) 0 ≤ |Csl| * |B| * X ^ o * Q ^ (-M) := by
    apply max_le
    · calc Csl * B * X ^ O' * Q ^ (-M) ≤ |Csl * B * X ^ O' * Q ^ (-M)| := le_abs_self _
        _ = |Csl| * |B| * X ^ O' * Q ^ (-M) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hXO0, abs_of_nonneg hQM]
        _ ≤ |Csl| * |B| * X ^ o * Q ^ (-M) := by gcongr
    · positivity
  calc Cm * (L' : ℝ) ^ Cm * max (Csl * B * X ^ O' * Q ^ (-M)) 0
      ≤ (c * (A0 ^ c * X ^ (o * c))) * (|Csl| * |B| * X ^ o * Q ^ (-M)) :=
        mul_le_mul h5 h6 (le_max_right _ _) (by positivity)
    _ = (c * A0 ^ c * |Csl| * |B| * (Lv : ℝ) ^ (o * (c + 1))) * Q ^ (-(M - o * (c + 1))) := by
        have eX : X ^ (o * c) * X ^ o = (Lv : ℝ) ^ (o * (c + 1)) * Q ^ (o * (c + 1)) := by
          rw [← Real.rpow_add hX0, hX, Real.mul_rpow (by positivity) (by linarith)]; ring_nf
        have eQ : Q ^ (o * (c + 1)) * Q ^ (-M) = Q ^ (-(M - o * (c + 1))) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
        calc c * (A0 ^ c * X ^ (o * c)) * (|Csl| * |B| * X ^ o * Q ^ (-M))
            = c * A0 ^ c * |Csl| * |B| * (X ^ (o * c) * X ^ o) * Q ^ (-M) := by ring
          _ = c * A0 ^ c * |Csl| * |B| * (Lv : ℝ) ^ (o * (c + 1)) * (Q ^ (o * (c + 1)) * Q ^ (-M)) := by rw [eX]; ring
          _ = _ := by rw [eQ]
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
theorem count_bound (Csl O' x n : ℝ) (Lv : ℕ) (hLv : 0 < Lv) (hx : 1 ≤ x) (h : n ≤ Csl * ((Lv : ℝ) * x) ^ O') :
    n ≤ (max 1 |Csl| * (Lv : ℝ) ^ |O'|) * x ^ |O'| := by
  have hLv1 : (1:ℝ) ≤ Lv := by exact_mod_cast hLv
  have hY1 : 1 ≤ (Lv : ℝ) * x := by nlinarith
  have hY0 : 0 ≤ ((Lv : ℝ) * x) ^ O' := by positivity
  calc n ≤ Csl * ((Lv : ℝ) * x) ^ O' := h
    _ ≤ max 1 |Csl| * ((Lv : ℝ) * x) ^ O' := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hY0
    _ ≤ max 1 |Csl| * ((Lv : ℝ) * x) ^ |O'| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY1 (le_abs_self _)) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by linarith) (by linarith)]; ring
end ArtinGaloisProofs.a12_l7n_exp7
