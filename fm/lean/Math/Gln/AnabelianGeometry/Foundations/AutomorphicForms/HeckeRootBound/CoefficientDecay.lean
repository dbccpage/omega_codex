import Mathlib
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain

def wS {k : ℕ} (u : (Fin (k + 1) → ℤ) → ℂ) (i : ℕ) (a : Fin (k + 1) → ℤ) : ℂ :=
  ∑ I ∈ (Finset.univ.filter fun j : Fin (k + 1) => i ≤ (j : ℕ)).powerset, (-1) ^ I.card * u (a + fun j => if j ∈ I then 1 else 0)

theorem wS_eq_succ_sub_shift {k : ℕ} (u : (Fin (k + 1) → ℤ) → ℂ) (i : Fin (k + 1)) (a : Fin (k + 1) → ℤ) :
    wS u i a = wS u (i + 1) a - wS u (i + 1) (a + Pi.single i 1) := by
  have e : (Finset.univ.filter fun j : Fin (k + 1) => (i : ℕ) ≤ (j : ℕ)) = insert i (Finset.univ.filter fun j : Fin (k + 1) => (i : ℕ) + 1 ≤ (j : ℕ)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  unfold wS
  rw [e, Finset.sum_powerset_insert (by simp), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  have hi : i ∉ I := fun h => by simpa using Finset.mem_powerset.1 hI h
  rw [Finset.card_insert_of_notMem hi, pow_succ]
  have : (a + fun j => if j ∈ insert i I then 1 else 0) = a + Pi.single i 1 + fun j => if j ∈ I then (1 : ℤ) else 0 := by
    ext j
    by_cases h : j = i
    · subst h; simp [hi]
    · simp [h]
  rw [this]; ring

theorem u_zero {k : ℕ} (u : (Fin (k + 1) → ℤ) → ℂ) (h0 : ∀ a, ¬ Antitone a → u a = 0)
    (h1 : ∀ a, Antitone a → 0 ≤ a (Fin.last k) → wS u 0 a = 0)
    (h2 : ∀ a, Tendsto (fun m : ℕ => u ((Pi.single 0 (m : ℤ) : Fin (k + 1) → ℤ) + a)) atTop (𝓝 0)) (a : Fin (k + 1) → ℤ) (ha : Antitone a) (hl : 0 ≤ a (Fin.last k)) : u a = 0 := by
  have key : ∀ i, i ≤ k + 1 → ∀ a, Antitone a → 0 ≤ a (Fin.last k) → wS u i a = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => h1
    | succ i ih =>
      intro hi a ha hl
      obtain ⟨i, rfl⟩ : ∃ j : Fin (k + 1), (j : ℕ) = i := ⟨⟨i, by omega⟩, rfl⟩
      by_contra hne
      have hm : ∀ m : ℕ, Antitone ((Pi.single i (m : ℤ) : Fin (k + 1) → ℤ) + a) ∧ wS u (i + 1) a = wS u (i + 1) (Pi.single i (m : ℤ) + a) := by
        intro m
        induction m with
        | zero => simpa using ha
        | succ m ihm =>
          have e : (Pi.single i ((m + 1 : ℕ) : ℤ) + a : Fin (k + 1) → ℤ) = Pi.single i (m : ℤ) + a + Pi.single i 1 := by
            rw [Nat.cast_succ, Pi.single_add]; abel
          have h3 := ih (by omega) _ ihm.1 (by
            have : (0 : ℤ) ≤ (Pi.single i (m : ℤ) : Fin (k + 1) → ℤ) (Fin.last k) := by
              rw [Pi.single_apply]; split_ifs <;> simp
            simp only [Pi.add_apply]; omega)
          rw [wS_eq_succ_sub_shift, sub_eq_zero, ← ihm.2] at h3
          rw [e]
          refine ⟨?_, h3⟩
          by_contra hna
          apply hne
          rw [h3]
          refine Finset.sum_eq_zero fun I hI => ?_
          rw [h0, mul_zero]
          intro hA
          apply hna
          generalize (Pi.single i (m : ℤ) + a : Fin (k + 1) → ℤ) = b at *
          intro j j' hj
          have h4 := ihm.1 hj
          have h5 := hA hj
          by_cases e1 : j' = i
          · subst e1
            have n1 : j ∉ I := fun h => by have := Finset.mem_powerset.1 hI h; simp at this; omega
            have n2 : j' ∉ I := fun h => by simpa using Finset.mem_powerset.1 hI h
            simpa [n1, n2] using h5
          · simp only [Pi.add_apply, Pi.single_apply, if_neg e1]; split_ifs <;> omega
      by_cases e0 : i = 0
      · subst e0
        have t : Tendsto (fun m : ℕ => wS u ((0 : Fin (k + 1)) + 1) (Pi.single 0 (m : ℤ) + a)) atTop (𝓝 0) := by
          unfold wS
          have := tendsto_finset_sum (Finset.univ.filter fun j : Fin (k + 1) => ((0 : Fin (k + 1)) : ℕ) + 1 ≤ (j : ℕ)).powerset
            (fun I _ => (h2 (a + fun j => if j ∈ I then 1 else 0)).const_mul ((-1 : ℂ) ^ I.card))
          simpa [add_assoc] using this
        simp only [← fun m => (hm m).2] at t
        exact hne (tendsto_const_nhds_iff.1 t)
      · have := (hm ((a 0 - a i).toNat + 1)).1 (Fin.zero_le i)
        simp [Ne.symm e0] at this
        omega
  have := key (k + 1) le_rfl a ha hl
  unfold wS at this
  rw [Finset.filter_eq_empty_iff.2 (fun j _ => by omega)] at this
  have e : (fun _ : Fin (k + 1) => (0 : ℤ)) = 0 := rfl
  simpa [e] using this

theorem beta_zero (L : ℕ → ℂ) (Q : ℕ → ℂ) (r n₁ : ℕ) (c : ℂ) (hc : c ≠ 0) (hL : ∀ n, n₁ ≤ n → ∑ i ∈ Finset.range (r + 1), Q i * L (n - i) = c)
    (β : ℕ → ℝ) (hβ : ∀ m, 0 ≤ β m) (δ d₀ : ℕ) (C : ℝ) (h : ∀ M d, d₀ ≤ d → M * δ ≤ d → ∑ m ∈ Finset.range M, β m * ‖L (d - m * δ)‖ ≤ C) :
    Tendsto β atTop (𝓝 0) := by
  refine Summable.tendsto_atTop_zero (summable_of_sum_range_le (c := (∑ i ∈ Finset.range (r + 1), ‖Q i‖ * C) / ‖c‖) hβ fun M => ?_)
  rw [le_div_iff₀ (norm_pos_iff.2 hc), Finset.sum_mul]
  calc _ ≤ ∑ m ∈ Finset.range M, ∑ i ∈ Finset.range (r + 1), ‖Q i‖ * (β m * ‖L (d₀ + M * δ + n₁ + r - i - m * δ)‖) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have h1 : m * δ ≤ M * δ := Nat.mul_le_mul_right _ (Finset.mem_range.1 hm).le
        rw [← hL (d₀ + M * δ + n₁ + r - m * δ) (by omega)]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hβ m)).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Nat.sub_right_comm]; ring
    _ ≤ _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i hi => ?_
        have := Finset.mem_range.1 hi
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h M _ (by omega) (by omega)) (norm_nonneg _)
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
