import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.FewDepths.ThreeDepths

namespace AbsoluteGrothendieck.ConfigurationProductFibres.FewDepths
open AbsoluteGrothendieck.ConfigurationProductFibres

theorem two_pos_of_nonneg_of_pairwise_ne {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (0 < x ∧ 0 < y) ∨ (0 < x ∧ 0 < z) ∨ (0 < y ∧ 0 < z) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hx.eq_or_lt with a | a <;> rcases hy.eq_or_lt with b | b <;> rcases hz.eq_or_lt with c | c <;>
    simp_all

theorem no_top_class_three_points {m : ℕ} (hm : 5 ≤ m) {a b d : Fin m → Fin m → ℝ} {c : ℝ} (h : isDepthTripleConstSum a b d c)
    {i j l : Fin m} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (p1 : 0 < a i j) (p2 : 0 < a i l) :
    False := by
  classical
  have hc : 1 < (({i, j, l} : Finset (Fin m))ᶜ).card := by
    have := Finset.card_le_three (a := i) (b := j) (c := l)
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨k, hk, k', hk', hkk⟩ := Finset.one_lt_card.1 hc
  have p3 := depth_pos_trans h.1 hij hil hjl p1 p2
  have key : ∀ k ∈ ({i, j, l} : Finset (Fin m))ᶜ, (i ≠ k ∧ j ≠ k ∧ l ≠ k) ∧
      ((0 < b i k ∧ 0 < b j k) ∨ (0 < b i k ∧ 0 < b l k) ∨ (0 < b j k ∧ 0 < b l k)) := by
    intro k hk
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hik : i ≠ k := Ne.symm hk.1
    have hjk : j ≠ k := Ne.symm hk.2.1
    have hlk : l ≠ k := Ne.symm hk.2.2
    have z1 : a i k = 0 := le_antisymm (not_lt.1 fun hp => no_top_class_four_points h hij hil hik hjl hjk hlk p1 p2 hp)
      (h.1.2.1 _ _ hik)
    have z2 := (depth_ne_and_eq_zero_of_pos h.1 hij hik p1 z1).2
    have z3 := (depth_ne_and_eq_zero_of_pos h.1 hil hik p2 z1).2
    exact ⟨⟨hik, hjk, hlk⟩, two_pos_of_nonneg_of_pairwise_ne (h.2.1.2.1 _ _ hik) (h.2.1.2.1 _ _ hjk) (h.2.1.2.1 _ _ hlk)
      (depth_triple_ne_and_midpoint h hij hil hjl hik hjk hlk p1 p2 p3 z1 z2 z3).1⟩
  have h' : isDepthTripleConstSum b a d c := ⟨h.2.1, h.1, h.2.2.1, fun i j e => by linarith [h.2.2.2 i j e]⟩
  have fin : ∀ u w, u ≠ w → u ≠ k → u ≠ k' → w ≠ k → w ≠ k' → 0 < b u k → 0 < b w k → 0 < b u k' →
      False := fun u w a1 a2 a3 a4 a5 q1 q2 q3 =>
    no_top_class_four_points h' a2.symm a4.symm hkk a1 a3 a5 (by rwa [h.2.1.1]) (by rwa [h.2.1.1])
      (depth_pos_trans h.2.1 a2 a3 hkk q1 q3)
  obtain ⟨⟨a1, a2, a3⟩, q⟩ := key k hk
  obtain ⟨⟨b1, b2, b3⟩, q'⟩ := key k' hk'
  rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> rcases q' with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · exact fin i j hij a1 b1 a2 b2 q1 q2 r1
  · exact fin i j hij a1 b1 a2 b2 q1 q2 r1
  · exact fin j i hij.symm a2 b2 a1 b1 q2 q1 r1
  · exact fin i l hil a1 b1 a3 b3 q1 q2 r1
  · exact fin i l hil a1 b1 a3 b3 q1 q2 r1
  · exact fin l i hil.symm a3 b3 a1 b1 q2 q1 r2
  · exact fin j l hjl a2 b2 a3 b3 q1 q2 r2
  · exact fin l j hjl.symm a3 b3 a2 b2 q2 q1 r2
  · exact fin j l hjl a2 b2 a3 b3 q1 q2 r1

theorem not_pos_of_two_depths_const_sum {m : ℕ} {a b : Fin m → Fin m → ℝ} {c : ℝ} (ha : Depth a) (hb : Depth b)
    (hs : ∀ i j, i ≠ j → a i j + b i j = c) {i j : Fin m} (hij : i ≠ j) (hp : 0 < a i j) : False := by
  obtain ⟨k, hik, z1⟩ := depth_exists_ne_eq_zero ha i
  obtain ⟨hjk, z2⟩ := depth_ne_and_eq_zero_of_pos ha hij hik hp z1
  have e1 := hs i j hij
  have e2 := hs i k hik
  have e3 := hs j k hjk
  have := hb.2.2.2 i k j hik hjk.symm hij
  rw [hb.1 k j] at this
  rcases min_le_iff.1 this with h | h <;> linarith

theorem few_depths_case_holds : DepthSystemSmallColourBound := by
  intro e m g c h hm
  have hij : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨s, hs⟩ := depth_system_exists_pos h hij
  refine ⟨?_, ?_⟩
  · by_contra he
    obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    · exact s.elim0
    · obtain ⟨k, l, hkl, h0⟩ := (h.1 0).2.2.1
      have := h.2.2 k l hkl
      rw [Fin.sum_univ_one, h0] at this
      exact h.2.1.ne this
    · have hsum : ∀ i j, i ≠ j → g 0 i j + g 1 i j = c := fun i j e => by
        rw [← h.2.2 i j e, Fin.sum_univ_two]
      obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      · exact not_pos_of_two_depths_const_sum (h.1 0) (h.1 1) hsum hij hs
      · exact not_pos_of_two_depths_const_sum (h.1 1) (h.1 0) (fun i j e => by rw [add_comm]; exact hsum i j e) hij hs
  · rintro rfl
    by_contra h4
    have h5 : 5 ≤ m := by omega
    have hsum : ∀ i j, i ≠ j → g 0 i j + g 1 i j + g 2 i j = c := fun i j e => by
      rw [← h.2.2 i j e, Fin.sum_univ_three]
    let i : Fin m := ⟨0, by omega⟩
    let f : Fin 4 → Fin m := fun r => ⟨r + 1, by omega⟩
    have hf : ∀ r, i ≠ f r := fun r => by simp [i, f]
    choose t ht using fun r => depth_system_exists_pos h (hf r)
    obtain ⟨r, r', hr, e⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by simp)
    have hff : f r ≠ f r' := fun e' => hr (Fin.ext (by simpa [f] using e'))
    have p1 := ht r
    have p2 := ht r'
    rw [← e] at p2
    generalize t r = u at p1 p2
    obtain rfl | rfl | rfl : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
    · exact no_top_class_three_points h5 ⟨h.1 0, h.1 1, h.1 2, hsum⟩ (hf r) (hf r') hff p1 p2
    · exact no_top_class_three_points h5 (c := c) ⟨h.1 1, h.1 0, h.1 2, fun i j e => by linarith [hsum i j e]⟩
        (hf r) (hf r') hff p1 p2
    · exact no_top_class_three_points h5 (c := c) ⟨h.1 2, h.1 0, h.1 1, fun i j e => by linarith [hsum i j e]⟩
        (hf r) (hf r') hff p1 p2

theorem depthSumLemma_of_clusters_chain_bound (hA : DepthSystemClusterDecomposition) (hC : ChainTestVectorExists) (hB : WeightedClusterFamilyBound) : DepthSumLemma := by
  intro e m g c hg hc hm hs hBig
  have h : Sys g c := ⟨hg, hc, hs⟩
  obtain ⟨h3, h4⟩ := few_depths_case_holds e m g c h hm
  rcases hBig with ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨n0, h1, h2, hlt⟩
  · omega
  · have := h4 h1
    omega
  · obtain ⟨m', rfl⟩ : ∃ m', n0 = m' + 1 := ⟨n0 - 1, by omega⟩
    obtain ⟨g', c', h'⟩ := depth_restriction_holds e m m' g c h (by omega) (by omega)
    obtain ⟨ι, _, col, I, a, lam, hCl⟩ := hA e m' g' c' h' (by omega)
    have := hB hC e _ ι col I a lam (by simpa using h1) hCl
    rw [Fintype.card_option, Fintype.card_fin] at this
    exact absurd hlt (not_lt.2 this)

end AbsoluteGrothendieck.ConfigurationProductFibres.FewDepths
