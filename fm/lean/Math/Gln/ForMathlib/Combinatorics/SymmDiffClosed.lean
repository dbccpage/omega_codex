import Gln.ForMathlib.Arithmetic.DivisorBound
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset symmDiff in
theorem Finset.exists_two_pow_card_le_of_symmDiff_mem {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} (closed : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ∆ t ∈ 𝒜) (nonempty : 𝒜.Nonempty) :
    ∃ I : Finset α, 2 ^ #I ≤ #𝒜 ∧ ∀ s ∈ 𝒜, s.Nonempty → ∃ a ∈ I, a ∈ s := by
  induction 𝒜 using strongInduction with | _ 𝒜 ih
  by_cases! empty : ∀ s ∈ 𝒜, ¬s.Nonempty
  · exact ⟨∅, by simpa, by grind⟩
  obtain ⟨d, hd, a, ha⟩ := empty
  have half : #{s ∈ 𝒜 | a ∉ s} ≤ #{s ∈ 𝒜 | a ∈ s} :=
    card_le_card_of_injOn (· ∆ d) (by grind [Set.MapsTo, mem_symmDiff])
      (symmDiff_left_injective d).injOn
  obtain ⟨I, small, meets⟩ := ih {s ∈ 𝒜 | a ∉ s} (filter_ssubset.2 ⟨d, hd, by simpa⟩)
    (by grind [mem_symmDiff]) ⟨d ∆ d, mem_filter.2 ⟨closed d hd d hd, by simp⟩⟩
  refine ⟨insert a I, ?_, fun s hs ne => ?_⟩
  · calc 2 ^ #(insert a I) ≤ 2 ^ #I * 2 := Nat.pow_le_pow_right two_pos (card_insert_le a I)
      _ ≤ #{s ∈ 𝒜 | a ∈ s} + #{s ∈ 𝒜 | a ∉ s} := by lia
      _ = #𝒜 := card_filter_add_card_filter_not _
  · rw [exists_mem_insert, or_iff_not_imp_left]
    exact fun off => meets s (mem_filter.2 ⟨hs, off⟩) ne

open Finset symmDiff Classical in
theorem Finset.card_filter_card_divisors_le {ι : Type*} {s : Finset ι} {d : ι → ℕ}
    (ne : ∀ i ∈ s, d i ≠ 0)
    (closed : ∀ i ∈ s, ∀ j ∈ s, ∃ k ∈ s, IsSquare (d i * d j * d k))
    (distinct : ∀ i ∈ s, ∀ j ∈ s, IsSquare (d i * d j) → i = j) (T : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (le : #s ≤ E ^ 8) : #{i ∈ s | #(d i).divisors ≤ T} ≤ T ^ 4 * E := by
  obtain rfl | nonempty := s.eq_empty_or_nonempty
  · simpa using by positivity
  let odd (i) := {l ∈ (d i).primeFactors | Odd ((d i).factorization l)}
  have mem_odd {i l} : l ∈ odd i ↔ Odd ((d i).factorization l) := by
    grind [Nat.support_factorization]
  have closed' : ∀ a ∈ s.image odd, ∀ b ∈ s.image odd, a ∆ b ∈ s.image odd := by
    simp only [forall_mem_image]
    intro i hi j hj
    obtain ⟨k, hk, x, square⟩ := closed i hi j hj
    refine mem_image.2 ⟨k, hk, ext fun l => ?_⟩
    have sum_eq : (d i).factorization l + (d j).factorization l + (d k).factorization l =
        2 * x.factorization l := by
      simpa [ne, hi, hj, hk, ← sq] using congr(($square).factorization l)
    simp only [mem_symmDiff, mem_odd, Nat.odd_iff]
    omega
  obtain ⟨I, small, meets⟩ := exists_two_pow_card_le_of_symmDiff_mem closed' (nonempty.image odd)
  have injOn : Set.InjOn (I ∩ odd ·) s := fun i hi j hj (traces : I ∩ odd i = I ∩ odd j) => by
    have same : odd i = odd j := by_contra fun ne => by
      obtain ⟨l, mem, differ⟩ :=
        meets _ (closed' _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj))
        (symmDiff_nonempty.2 ne)
      grind only [mem_symmDiff, mem_inter, Finset.ext_iff.1 traces l]
    exact distinct i hi j hj <| GeneralLemmas.isSquare_iff_even_factorization.2 fun l _ => by
      simp [ne i hi, ne j hj, Nat.even_add', ← mem_odd, same]
  have pow_le : (1 / 16 + 1 : ℝ) ^ #I ≤ E := le_of_pow_le_pow_left₀ (by norm_num) hE <|
    calc _ ≤ (2 : ℝ) ^ #I := by
          rw [pow_right_comm]
          gcongr
          norm_num
      _ ≤ E ^ 8 := le_trans (mod_cast small.trans card_image_le) le
  have one_le (i) (hi : i ∈ s) (few : #(d i).divisors ≤ T) :
      (1 : ℝ) ≤ T ^ 4 * (1 / 16) ^ #(I ∩ odd i) := by
    have many : 2 ^ #(I ∩ odd i) ≤ #(d i).divisors := by
      grw [inter_subset_right, card_filter_le, Nat.two_pow_card_primeFactors_le (ne i hi).bot_lt]
    grw [← few, ← many]
    simp [pow_right_comm _ _ 4]
    norm_num
  calc _ = ∑ i ∈ s with #(d i).divisors ≤ T, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ I.powerset, (T ^ 4 * (1 / 16) ^ #u : ℝ) :=
        sum_le_sum_of_injOn _ (injOn.mono (filter_subset _ s))
          (image_subset_iff.2 fun _ _ => by simp)
          (fun i hi => one_le i (mem_filter.1 hi).1 (mem_filter.1 hi).2) fun _ _ _ => by positivity
    _ = T ^ 4 * (1 / 16 + 1) ^ #I := by simp [← sum_pow_mul_eq_add_pow, mul_sum]
    _ ≤ _ := by grw [pow_le]
