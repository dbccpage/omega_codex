import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.ValuationDepths.HolderEmbedding

namespace AbsoluteGrothendieck.ConfigurationProductFibres.A
open AbsoluteGrothendieck.ConfigurationProductFibres

theorem a_real (hT : DepthSumLemma) {e m : ℕ} (r : Fin e → Fin m → Fin m → ℝ) (i0 j0 : Fin m) (h0 : i0 ≠ j0)
    (hs : ∀ s i j, r s i j = r s j i)
    (hu : ∀ s i j k, i ≠ j → j ≠ k → i ≠ k → min (r s i j) (r s j k) ≤ r s i k)
    (hz : ∀ s, r s i0 j0 = 0) (hsum : ∀ i j, i ≠ j → ∑ s, r s i j = 0)
    (hne : ∃ s i j, i ≠ j ∧ r s i j ≠ 0) : ¬ Big e (m + 1) := by
  classical
  have hmin : ∀ s, ∃ q : Fin m × Fin m, q.1 ≠ q.2 ∧ ∀ i j, i ≠ j → r s q.1 q.2 ≤ r s i j := by
    intro s
    obtain ⟨q, hq, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun q : Fin m × Fin m => q.1 ≠ q.2)
      (fun q => r s q.1 q.2) ⟨(i0, j0), by simpa using h0⟩
    exact ⟨q, by simpa using hq, fun i j h => hm (i, j) (by simpa using h)⟩
  choose q hq hm using hmin
  have hμ : ∀ s, 0 ≤ -r s (q s).1 (q s).2 := fun s => by
    have := hm s i0 j0 h0
    rw [hz] at this
    linarith
  refine hT e m (fun s i j => r s i j - r s (q s).1 (q s).2) (∑ s, -r s (q s).1 (q s).2)
    (fun s => ⟨fun i j => by simp only [hs s i j], fun i j h => sub_nonneg.2 (hm s i j h),
      ⟨_, _, hq s, sub_self _⟩, fun i j k h1 h2 h3 => ?_⟩) ?_ ?_ ?_
  · simp only [min_sub_sub_right]
    exact sub_le_sub_right (hu s i j k h1 h2 h3) _
  · refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hμ s) fun h => ?_
    obtain ⟨s, i, j, hij, hr⟩ := hne
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hμ s).1 h.symm
    have h2 : ∀ s ∈ (Finset.univ : Finset (Fin e)), 0 ≤ r s i j := fun s hs' => by
      have := h1 s hs'
      have := hm s i j hij
      linarith
    exact hr ((Finset.sum_eq_zero_iff_of_nonneg h2).1 (hsum i j hij) s (Finset.mem_univ s))
  · have := i0.2
    have := j0.2
    have : (i0 : ℕ) ≠ j0 := fun h => h0 (Fin.ext h)
    omega
  · intro i j h
    rw [Finset.sum_sub_distrib, hsum i j h, Finset.sum_neg_distrib, zero_sub]

theorem a_group (hT : DepthSumLemma) {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {e m : ℕ} (v : Fin e → Fin m → Fin m → G) (i0 j0 : Fin m) (h0 : i0 ≠ j0)
    (hs : ∀ s i j, v s i j = v s j i)
    (hu : ∀ s i j k, i ≠ j → j ≠ k → i ≠ k → v s i k ≤ max (v s i j) (v s j k))
    (hz : ∀ s, v s i0 j0 = 0) (hsum : ∀ i j, i ≠ j → ∑ s, v s i j = 0)
    (hne : ∃ s i j, i ≠ j ∧ v s i j ≠ 0) : ¬ Big e (m + 1) := by
  classical
  obtain ⟨s1, i1, j1, h1, hv1⟩ := hne
  obtain ⟨q, hq, hm⟩ := Finset.exists_max_image
    (Finset.univ.filter fun q : Fin e × Fin m × Fin m => q.2.1 ≠ q.2.2)
    (fun q => |v q.1 q.2.1 q.2.2|) ⟨(s1, i1, j1), by simpa using h1⟩
  have hq' : q.2.1 ≠ q.2.2 := by simpa using hq
  set γ := |v q.1 q.2.1 q.2.2| with hγdef
  have hm' : ∀ s i j, i ≠ j → |v s i j| ≤ γ := fun s i j h => hm (s, i, j) (by simpa using h)
  have hγ : 0 < γ := (abs_pos.2 hv1).trans_le (hm' _ _ _ h1)
  let H : AddSubgroup G :=
    { carrier := {a | ∃ n : ℕ, |a| ≤ n • γ}
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨k, hk⟩
        exact ⟨n + k, by rw [add_nsmul]; exact (abs_add_le a b).trans (add_le_add hn hk)⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro a ⟨n, hn⟩
        exact ⟨n, by rwa [abs_neg]⟩ }
  have hγH : γ ∈ H := ⟨1, by rw [one_nsmul, abs_of_pos hγ]⟩
  obtain ⟨φ, hφ, hφ1⟩ := a_holder (G := H) (γ := ⟨γ, hγH⟩) hγ fun a => by
    obtain ⟨n, hn⟩ := a.2
    refine ⟨n, abs_le.2 ?_⟩
    exact abs_le.1 hn
  have hmem : ∀ s i j, (if i = j then 0 else v s i j) ∈ H := fun s i j => by
    split_ifs with h
    · exact H.zero_mem
    · exact ⟨1, by rw [one_nsmul]; exact hm' s i j h⟩
  let w : Fin e → Fin m → Fin m → H := fun s i j => ⟨_, hmem s i j⟩
  have hw : ∀ s i j, i ≠ j → (w s i j : G) = v s i j := fun s i j h => if_neg h
  refine a_real hT (fun s i j => -φ (w s i j)) i0 j0 h0 (fun s i j => ?_) (fun s i j k a b c => ?_)
    (fun s => ?_) (fun i j h => ?_) ⟨q.1, q.2.1, q.2.2, hq', ?_⟩
  · have : w s i j = w s j i := Subtype.ext (by
      by_cases h : i = j
      · rw [h]
      · rw [hw s i j h, hw s j i (Ne.symm h), hs])
    simp only [this]
  · have := hu s i j k a b c
    rw [← hw s i j a, ← hw s j k b, ← hw s i k c] at this
    rcases le_max_iff.1 this with h | h
    · exact (min_le_left _ _).trans (neg_le_neg (hφ h))
    · exact (min_le_right _ _).trans (neg_le_neg (hφ h))
  · have : w s i0 j0 = 0 := Subtype.ext (by rw [hw s _ _ h0, hz]; rfl)
    simp only [this, map_zero, neg_zero]
  · have : ∑ s, w s i j = 0 := Subtype.ext (by
      rw [AddSubgroup.val_finset_sum, Finset.sum_congr rfl fun s _ => hw s i j h, hsum i j h]; rfl)
    rw [Finset.sum_neg_distrib, ← map_sum, this, map_zero, neg_zero]
  · rcases abs_choice (v q.1 q.2.1 q.2.2) with h | h
    · have : w q.1 q.2.1 q.2.2 = ⟨γ, hγH⟩ := Subtype.ext (by rw [hw _ _ _ hq']; exact h.symm)
      simp only [this, hφ1]
      norm_num
    · have : w q.1 q.2.1 q.2.2 = -⟨γ, hγH⟩ := Subtype.ext (by
        rw [hw _ _ _ hq']
        show _ = -γ
        rw [hγdef, h, neg_neg])
      simp only [this, map_neg, hφ1]
      norm_num

end AbsoluteGrothendieck.ConfigurationProductFibres.A
