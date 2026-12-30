import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

open Filter
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SatakeMultisetUltralimit
open GeneralLinearForms.EisensteinSums

theorem ulim (U : Ultrafilter ℕ) (f : ℕ → ℕ) (N : ℕ) (hf : ∀ j, f j ≤ N) : ∃ a, ∀ᶠ j in (U : Filter ℕ), f j = a := by
  have hu : (⋃ a ∈ Set.Iic N, {j | f j = a}) ∈ U := by
    have : (⋃ a ∈ Set.Iic N, {j | f j = a}) = Set.univ := by
      ext j; simp [hf j]
    rw [this]; exact Filter.univ_mem
  obtain ⟨a, -, ha⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Iic N)).1 hu
  exact ⟨a, ha⟩

theorem main : MultisetUltrafilterLimit := by
  intro X U Z N hN
  have hle : ∀ V, MultisetCountsTendsto U Z V → ∀ᶠ j in (U : Filter ℕ), V ≤ Z j := by
    intro V hV
    filter_upwards [(Filter.eventually_all_finset V.toFinset).2 fun x _ => hV x] with j hj
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ V
    · exact (hj x (Multiset.mem_toFinset.2 hx)).ge
    · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
  refine ⟨?_, fun V hV => ⟨hle V hV, fun V' hV' => ?_⟩⟩
  · have hlim : ∀ x : X, ∃ a : ℕ, ∀ᶠ j in (U : Filter ℕ), (Z j).count x = a := fun x =>
      ulim U (fun j => (Z j).count x) N (fun j => (Multiset.count_le_card x (Z j)).trans (hN j))
    choose A0 hA0 using hlim
    have hcard : ∀ s : Finset X, (∀ x ∈ s, A0 x ≠ 0) → s.card ≤ N := by
      intro s hs
      obtain ⟨j, hj⟩ := ((Filter.eventually_all_finset s).2 fun x _ => hA0 x).exists
      have hsub : s ⊆ (Z j).toFinset := fun x hx => by
        rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, hj x hx]; exact hs x hx
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (hN j))
    have hfin : (Function.support A0).Finite := by
      by_contra hinf
      obtain ⟨s, hs, hsc⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
      have := hcard s (fun x hx => hs hx)
      omega
    let A : Multiset X := Finsupp.toMultiset (Finsupp.ofSupportFinite A0 hfin)
    have hA : ∀ x, A.count x = A0 x := fun x => by
      simp only [A, Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe]
    have hL : MultisetCountsTendsto U Z A := fun x => by rw [hA]; exact hA0 x
    obtain ⟨j, hj⟩ := (hle A hL).exists
    exact ⟨A, hL, (Multiset.card_le_card hj).trans (hN j)⟩
  · ext x
    obtain ⟨j, h1, h2⟩ := ((hV x).and (hV' x)).exists
    exact h2.symm.trans h1

end GeneralLinearForms.Proofs₂.SatakeMultisetUltralimit
