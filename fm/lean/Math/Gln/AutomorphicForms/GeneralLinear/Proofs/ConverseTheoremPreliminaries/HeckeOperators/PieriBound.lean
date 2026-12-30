import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.PieriDeterminant

open Matrix Finset

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriBound
open GeneralLinearForms.ConverseTheoremPreliminaries

theorem expo (n t : ℕ) (tpos : 0 < t) : n * n + (n + 1) * (2 * t + n) * n + n * t ≤ 8 * (n + 1) ^ 3 * t := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  ring_nf
  nlinarith [Nat.zero_le (n * u), Nat.zero_le (n * n * u), Nat.zero_le (n * n * n * u), Nat.zero_le (n * n * n)]

theorem main : SymmetricFunctions.PieriFunctionUniqueness → PieriSolutionBound := by
  intro huq n
  refine ⟨8 * (n + 1) ^ 3, ?_⟩
  intro Q a s hQ ha hp hs0 l
  obtain ⟨z, hz⟩ := ex_z a hp.card
  have hzQ : ∀ j, Q⁻¹ ≤ ‖z j‖ ∧ ‖z j‖ ≤ Q := fun j =>
    ha _ (by rw [hz]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
  have hprod : a.prod = ∏ j, z j := by rw [hz]; rfl
  have hP : ∏ j, z j ≠ 0 := hprod ▸ hp.ne
  have hdet : IsUnit (UpperBidiagonalMatrix z) := by rw [Matrix.isUnit_iff_isUnit_det, det_Cm]; exact hP.isUnit
  have hU : ((hdet.unit : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = UpperBidiagonalMatrix z := hdet.unit_spec
  set U := hdet.unit
  have hD := pieri_Dp a z hz hp.card hp.ne U hU
  have h0a : Antitone (0 : Fin n → ℤ) := fun _ _ _ => le_rfl
  have hsD : s = DominantDeterminant U := by
    have h0 := huq n a (s - DominantDeterminant U) (pieri_sub hp hD) (by
      simp only [Pi.sub_apply, hs0, DominantDeterminant, if_pos h0a, M_zero U z hU, sub_self])
    exact sub_eq_zero.mp h0
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  by_cases hl : Antitone l
  swap
  · rw [hp.zero l hl, norm_zero]; positivity
  set t := ∑ j, (l j).natAbs with ht
  have hlj : ∀ j, -(t : ℤ) ≤ l j ∧ l j ≤ t := fun j => by
    have h1 : (l j).natAbs ≤ t :=
      Finset.single_le_sum (f := fun j => (l j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    apply abs_le.mp; rw [← Int.natCast_natAbs]; exact_mod_cast h1
  rcases Nat.eq_zero_or_pos t with h0 | tpos
  · have hl0 : l = 0 := funext fun j => by
      have := hlj j; rw [h0] at this; simp only [Pi.zero_apply]; omega
    rw [h0]; rw [hl0, hs0]; simp
  have hl' : Antitone (fun j => l j + (t : ℤ)) := fun x y h => by simp only; linarith [hl h]
  have hs' := shift hp l hl t
  have hs'D : s (fun j => l j + (t : ℤ)) = (M U (fun j => l j + (t : ℤ))).det := by rw [hsD]; exact if_pos hl'
  set K : ℝ := ((n : ℝ) + 1) * Q with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hent : ∀ k j, ‖M U (fun j => l j + (t : ℤ)) k j‖ ≤ K ^ (2 * t + n) := by
    intro k j
    have hk := hlj k
    have hkn := k.isLt
    obtain ⟨e, he, he2⟩ : ∃ e : ℕ, l k + (t : ℤ) + sh k = e ∧ e ≤ 2 * t + n :=
      ⟨(l k + t + sh k).toNat, by simp only [sh]; omega, by simp only [sh]; omega⟩
    show ‖R U (l k + (t : ℤ) + sh k) j‖ ≤ _
    rw [he, R_nat U z hU]
    calc _ ≤ K ^ e := pow_norm (UpperBidiagonalMatrix z) Q hQ0 (Cm_norm z Q hQ1 fun j => (hzQ j).2) e j
      _ ≤ K ^ (2 * t + n) := pow_le_pow_right₀ hK1 he2
  have hdb := det_norm_le _ _ hent
  have hPQ : 1 ≤ ‖a.prod‖ * Q ^ n := by
    rw [hprod, norm_prod]
    have e : ∏ j, (‖z j‖ * Q) = (∏ j, ‖z j‖) * Q ^ n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← e]
    calc (1 : ℝ) = ∏ _j : Fin n, (1 : ℝ) := by simp
      _ ≤ ∏ j, (‖z j‖ * Q) := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => by
          have := (hzQ j).1
          calc (1 : ℝ) = Q⁻¹ * Q := (inv_mul_cancel₀ (by linarith)).symm
            _ ≤ ‖z j‖ * Q := mul_le_mul_of_nonneg_right this hQ0)
  have hsl : ‖s l‖ ≤ n.factorial * (K ^ (2 * t + n)) ^ n * Q ^ (n * t) := by
    calc ‖s l‖ ≤ ‖s l‖ * (‖a.prod‖ * Q ^ n) ^ t := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hPQ)
      _ = ‖s (fun j => l j + (t : ℤ))‖ * Q ^ (n * t) := by
          rw [hs', norm_mul, norm_pow, mul_pow, pow_mul]; ring
      _ ≤ _ := by rw [hs'D]; exact mul_le_mul_of_nonneg_right hdb (by positivity)
  have hn1 : ((n : ℝ) + 1) ≤ Q ^ n := by
    calc ((n : ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast succ_le_two_pow n
      _ ≤ Q ^ n := pow_le_pow_left₀ (by norm_num) hQ n
  have hfac : (n.factorial : ℝ) ≤ Q ^ (n * n) := by
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ ((n : ℝ) + 1) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ (Q ^ n) ^ n := pow_le_pow_left₀ (by positivity) hn1 n
      _ = Q ^ (n * n) := by rw [← pow_mul]
  have hKQ : K ≤ Q ^ (n + 1) := by
    rw [hK, pow_succ]; exact mul_le_mul_of_nonneg_right hn1 hQ0
  calc ‖s l‖ ≤ Q ^ (n * n) * ((Q ^ (n + 1)) ^ (2 * t + n)) ^ n * Q ^ (n * t) := by
        refine hsl.trans (mul_le_mul_of_nonneg_right (mul_le_mul hfac
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hKQ _) _) (by positivity) (by positivity))
          (by positivity))
    _ = Q ^ (n * n + (n + 1) * (2 * t + n) * n + n * t) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ Q ^ (8 * (n + 1) ^ 3 * t) := pow_le_pow_right₀ hQ1 (expo n t tpos)

end GeneralLinearForms.Proofs₂.PieriBound
