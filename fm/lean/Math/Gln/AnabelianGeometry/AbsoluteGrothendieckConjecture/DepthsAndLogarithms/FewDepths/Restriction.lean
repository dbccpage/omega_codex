import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntermediateStatements

namespace AbsoluteGrothendieck.ConfigurationProductFibres.FewDepths
open AbsoluteGrothendieck.ConfigurationProductFibres

theorem depth_exists_ne_eq_zero {m : ℕ} {g : Fin m → Fin m → ℝ} (h : Depth g) (i : Fin m) : ∃ k, i ≠ k ∧ g i k = 0 := by
  obtain ⟨hs, hp, ⟨k, l, hkl, h0⟩, hu⟩ := h
  by_cases h1 : i = k
  · exact ⟨l, h1 ▸ hkl, h1 ▸ h0⟩
  by_cases h2 : i = l
  · exact ⟨k, h1, by rw [h2, hs, h0]⟩
  have := hu k i l (Ne.symm h1) h2 hkl
  rw [h0] at this
  rcases min_le_iff.1 this with h | h
  · exact ⟨k, h1, le_antisymm (by rwa [hs]) (hp _ _ h1)⟩
  · exact ⟨l, h2, le_antisymm h (hp _ _ h2)⟩

theorem depth_system_exists_pos {e m : ℕ} {g : Fin e → Fin m → Fin m → ℝ} {c : ℝ} (h : Sys g c) {i j : Fin m} (hij : i ≠ j) :
    ∃ s, 0 < g s i j := by
  by_contra hc
  have : ∑ s, g s i j ≤ 0 := Finset.sum_nonpos fun s _ => not_lt.1 fun h => hc ⟨s, h⟩
  rw [h.2.2 i j hij] at this
  exact absurd h.2.1 (not_lt.2 this)

theorem exists_normalized_depth_system {e m : ℕ} (r : Fin e → Fin m → Fin m → ℝ) (c : ℝ) (hs : ∀ s i j, r s i j = r s j i)
    (hu : ∀ s i j k, i ≠ j → j ≠ k → i ≠ k → min (r s i j) (r s j k) ≤ r s i k)
    (hsum : ∀ i j, i ≠ j → ∑ s, r s i j = c) (s0 : Fin e) (i0 j0 k0 : Fin m) (h1 : i0 ≠ j0)
    (h2 : i0 ≠ k0) (hlt : r s0 i0 k0 < r s0 i0 j0) :
    ∃ (g' : Fin e → Fin m → Fin m → ℝ) (c' : ℝ), Sys g' c' := by
  classical
  have hmin : ∀ s, ∃ q : Fin m × Fin m, q.1 ≠ q.2 ∧ ∀ i j, i ≠ j → r s q.1 q.2 ≤ r s i j := by
    intro s
    obtain ⟨q, hq, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun q : Fin m × Fin m => q.1 ≠ q.2)
      (fun q => r s q.1 q.2) ⟨(i0, j0), by simpa using h1⟩
    exact ⟨q, by simpa using hq, fun i j h => hm (i, j) (by simpa using h)⟩
  choose q hq hm using hmin
  have hsum' : ∀ i j, i ≠ j → ∑ s, (r s i j - r s (q s).1 (q s).2) = c - ∑ s, r s (q s).1 (q s).2 :=
    fun i j h => by rw [Finset.sum_sub_distrib, hsum i j h]
  refine ⟨fun s i j => r s i j - r s (q s).1 (q s).2, c - ∑ s, r s (q s).1 (q s).2,
    fun s => ⟨fun i j => by simp only [hs s i j], fun i j h => sub_nonneg.2 (hm s i j h),
      ⟨_, _, hq s, sub_self _⟩, fun i j k h1 h2 h3 => ?_⟩, ?_, hsum'⟩
  · simp only [min_sub_sub_right]
    exact sub_le_sub_right (hu s i j k h1 h2 h3) _
  · rw [← hsum' i0 j0 h1]
    exact Finset.sum_pos' (fun s _ => sub_nonneg.2 (hm s _ _ h1))
      ⟨s0, Finset.mem_univ _, sub_pos.2 ((hm s0 _ _ h2).trans_lt hlt)⟩

theorem depth_restriction_holds : DepthSystemRestriction := by
  classical
  intro e m m' g c h h3 hm
  have hij : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  generalize (⟨0, by omega⟩ : Fin m) = i at hij
  generalize (⟨1, by omega⟩ : Fin m) = j at hij
  obtain ⟨s, hs⟩ := depth_system_exists_pos h hij
  obtain ⟨k, hik, hk⟩ := depth_exists_ne_eq_zero (h.1 s) i
  obtain ⟨t, ht, hc⟩ := Finset.exists_superset_card_eq (s := ({i, j, k} : Finset (Fin m))) (n := m')
    (Finset.card_le_three.trans h3) (by simpa using hm)
  let E := t.equivFinOfCardEq hc
  let f : Fin m' → Fin m := fun a => (E.symm a : Fin m)
  have hf : ∀ {a b}, a ≠ b → f a ≠ f b := fun hab h' => hab (E.symm.injective (Subtype.ext h'))
  have hE : ∀ x (hx : x ∈ t), f (E ⟨x, hx⟩) = x := fun x hx => by simp [f]
  have hi : i ∈ t := ht (by simp)
  have hj : j ∈ t := ht (by simp)
  have hk' : k ∈ t := ht (by simp)
  refine exists_normalized_depth_system (fun s a b => g s (f a) (f b)) c (fun s a b => (h.1 s).1 _ _)
    (fun s a b d h1 h2 h3 => (h.1 s).2.2.2 _ _ _ (hf h1) (hf h2) (hf h3))
    (fun a b hab => h.2.2 _ _ (hf hab)) s (E ⟨i, hi⟩) (E ⟨j, hj⟩) (E ⟨k, hk'⟩)
    (fun h' => hij (congrArg Subtype.val (E.injective h')))
    (fun h' => hik (congrArg Subtype.val (E.injective h'))) ?_
  simp only [hE, hk]
  exact hs

end AbsoluteGrothendieck.ConfigurationProductFibres.FewDepths
