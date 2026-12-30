import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriTail
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}

theorem split (n : ℕ) (f : Finset (Fin (m + 1)) → ℂ) :
    ∑ I ∈ Finset.powersetCard (n + 1) (Finset.univ : Finset (Fin (m + 1))), f I =
      ∑ I ∈ Finset.powersetCard (n + 1) (Finset.univ : Finset (Fin m)), f (I.map (Fin.succEmb m)) +
        ∑ I ∈ Finset.powersetCard n (Finset.univ : Finset (Fin m)), f (insert 0 (I.map (Fin.succEmb m))) := by
  have h0 : (0 : Fin (m + 1)) ∉ (Finset.univ : Finset (Fin m)).map (Fin.succEmb m) := by simp [Fin.succ_ne_zero]
  have h0' : ∀ I ∈ Finset.powersetCard n ((Finset.univ : Finset (Fin m)).map (Fin.succEmb m)), (0 : Fin (m + 1)) ∉ I := fun I hI h =>
    h0 ((Finset.mem_powersetCard.1 hI).1 h)
  have hu : (Finset.univ : Finset (Fin (m + 1))) = insert 0 ((Finset.univ : Finset (Fin m)).map (Fin.succEmb m)) := by
    rw [Fin.univ_succ, Finset.cons_eq_insert]; rfl
  rw [hu, Finset.powersetCard_succ_insert h0, Finset.sum_union, Finset.sum_image, Finset.powersetCard_map, Finset.powersetCard_map,
    Finset.sum_map, Finset.sum_map]
  · rfl
  · intro I hI I' hI' e
    have := congrArg (fun s => s.erase 0) e
    simpa [Finset.erase_insert (h0' I hI), Finset.erase_insert (h0' I' hI')] using this
  · rw [Finset.disjoint_left]
    intro I hI hI'
    obtain ⟨I', _, rfl⟩ := Finset.mem_image.1 hI'
    exact h0 ((Finset.mem_powersetCard.1 hI).1 (Finset.mem_insert_self _ _))

theorem tl1 (l : Fin (m + 1) → ℤ) (I : Finset (Fin m)) : tl (fun j => l j - if j ∈ I.map (Fin.succEmb m) then 1 else 0) = fun j => tl l j - if j ∈ I then 1 else 0 := by
  funext j; simp [tl]

theorem tl2 (l : Fin (m + 1) → ℤ) (I : Finset (Fin m)) : tl (fun j => l j - if j ∈ insert 0 (I.map (Fin.succEmb m)) then 1 else 0) = fun j => tl l j - if j ∈ I then 1 else 0 := by
  funext j; simp [tl, Fin.succ_ne_zero]

theorem antitone_tail₂ {l : Fin (m + 1) → ℤ} (h : Antitone l) : Antitone (tl l) := fun a b hab => h (Fin.succ_le_succ_iff.2 hab)

theorem antitone_and_exists_of_esymmOperator_ne_zero {n : ℕ} {i : ℕ} {c : (Fin n → ℤ) → ℂ} {t : Fin n → ℤ} (h : ElementaryShiftOnSequences i c t ≠ 0) : Antitone t ∧ ∃ I : Finset (Fin n), c (fun j => t j - if j ∈ I then 1 else 0) ≠ 0 := by
  unfold ElementaryShiftOnSequences at h
  by_cases hA : Antitone t
  · rw [if_pos hA] at h
    obtain ⟨I, _, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨hA, I, hI⟩
  · rw [if_neg hA] at h; exact absurd rfl h

theorem main : St_tail := by
  intro m i α J B c s hα hR
  obtain ⟨h1, h2⟩ := hR
  refine ⟨fun l hl => ?_, fun t ht => ?_⟩
  · show ElementaryShiftOnSequences (i + 1) s l = α ^ l 0 * (ElementaryShiftOnSequences (i + 1) c (tl l) + α⁻¹ * ElementaryShiftOnSequences i c (tl l))
    have hJ : J + 1 ≤ l 0 := (le_max_left _ _).trans hl
    have hB : B + 2 ≤ l 0 := (le_max_right _ _).trans hl
    by_cases hA : Antitone l
    · have hT := antitone_tail₂ hA
      unfold ElementaryShiftOnSequences
      rw [if_pos hA, if_pos hT, if_pos hT, split, mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun I _ => ?_
        have e0 : (l 0 - if (0 : Fin (m + 1)) ∈ I.map (Fin.succEmb m) then 1 else 0) = l 0 := by simp [Fin.succ_ne_zero]
        rw [h1 _ (by rw [e0]; omega), e0, tl1]
      · refine Finset.sum_congr rfl fun I _ => ?_
        have e0 : (l 0 - if (0 : Fin (m + 1)) ∈ insert 0 (I.map (Fin.succEmb m)) then 1 else 0) = l 0 - 1 := by simp
        rw [h1 _ (by rw [e0]; omega), e0, tl2, zpow_sub_one₀ hα]
    · have z : ∀ n, ElementaryShiftOnSequences n c (tl l) = 0 := fun n => by
        by_contra hne
        obtain ⟨hT, I, hI⟩ := antitone_and_exists_of_esymmOperator_ne_zero hne
        refine hA fun a b hab => ?_
        induction a using Fin.cases with
        | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (by simp [Fin.le_def])
          | succ b => exact hT (Fin.succ_le_succ_iff.1 hab)
        | zero =>
          induction b using Fin.cases with
          | zero => exact le_rfl
          | succ b =>
            have := ((h2 _ hI).2 b).2
            have e : tl l b = l b.succ := rfl
            split_ifs at this <;> omega
      rw [z, z, mul_zero, add_zero, mul_zero]
      unfold ElementaryShiftOnSequences; rw [if_neg hA]
  · have ht : ElementaryShiftOnSequences (i + 1) c t + α⁻¹ * ElementaryShiftOnSequences i c t ≠ 0 := ht
    have : ElementaryShiftOnSequences (i + 1) c t ≠ 0 ∨ ElementaryShiftOnSequences i c t ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ht (by rw [hn.1, hn.2, mul_zero, add_zero])
    have key : ∀ n, ElementaryShiftOnSequences n c t ≠ 0 → Antitone t ∧ ∀ j, 0 ≤ t j ∧ t j ≤ B + 1 := fun n hn => by
      obtain ⟨hT, I, hI⟩ := antitone_and_exists_of_esymmOperator_ne_zero hn
      refine ⟨hT, fun j => ?_⟩
      have := (h2 _ hI).2 j
      split_ifs at this <;> constructor <;> omega
    rcases this with h | h
    · exact key _ h
    · exact key _ h

end GeneralLinearForms.Proofs₂.PieriTail
