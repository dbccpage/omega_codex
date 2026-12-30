import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GraphFlows
open Finset

theorem laminar_exists_pair_mem_iff_subset {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] (I : K → Finset X)
    (hI : Function.Injective I) (hne : ∀ j, (I j).Nonempty)
    (hlam : ∀ j j', I j ⊆ I j' ∨ I j' ⊆ I j ∨ Disjoint (I j) (I j')) (j : K) :
    ∃ b b', ∀ j', (b ∈ I j' ∧ b' ∈ I j') ↔ I j ⊆ I j' := by
  classical
  obtain ⟨b, hb⟩ := hne j
  set P := univ.filter (fun j' => I j' ⊂ I j ∧ b ∈ I j') with hP
  rcases P.eq_empty_or_nonempty with hPe | hPn
  · refine ⟨b, b, fun j' => ⟨fun ⟨h1, _⟩ => ?_, fun h => ⟨h hb, h hb⟩⟩⟩
    rcases hlam j j' with h | h | h
    · exact h
    · by_cases heq : I j' = I j
      · exact heq ▸ subset_refl _
      · exfalso
        have : j' ∈ P := by
          rw [hP, mem_filter]; exact ⟨mem_univ _, ssubset_of_subset_of_ne h heq, h1⟩
        rw [hPe] at this; exact absurd this (notMem_empty _)
    · exact absurd h1 (Finset.disjoint_left.mp h hb)
  · obtain ⟨C, hC, hCmax⟩ := P.exists_max_image (fun j' => (I j').card) hPn
    rw [hP, mem_filter] at hC
    obtain ⟨b', hb'j, hb'C⟩ := exists_of_ssubset hC.2.1
    refine ⟨b, b', fun j' => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨h hb, h hb'j⟩⟩⟩
    rcases hlam j j' with h | h | h
    · exact h
    · by_cases heq : I j' = I j
      · exact heq ▸ subset_refl _
      · exfalso
        have hj'P : j' ∈ P := by
          rw [hP, mem_filter]; exact ⟨mem_univ _, ssubset_of_subset_of_ne h heq, h1⟩
        have hle := hCmax j' hj'P
        rcases hlam C j' with h' | h' | h'
        · have hss : I C ⊂ I j' := ssubset_of_subset_of_ne h' (fun e => hb'C (e ▸ h2))
          exact absurd (card_lt_card hss) (not_lt.mpr hle)
        · exact hb'C (h' h2)
        · exact absurd h1 (Finset.disjoint_left.mp h' hC.2.2)
    · exact absurd h1 (Finset.disjoint_left.mp h hb)

theorem laminarFamilySingletons_holds (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilySingletons p := by
  intro X K _ _ _ I a hI hne _ hlam hsum
  classical
  have hsup : ∀ j, ∑ j' ∈ univ.filter (fun j' => I j ⊆ I j'), a j' = 0 := by
    intro j
    obtain ⟨b, b', hbb⟩ := laminar_exists_pair_mem_iff_subset I hI hne hlam j
    have h := hsum b b'
    rw [← h]
    apply sum_congr _ (fun _ _ => rfl)
    ext j'; simp only [mem_filter, mem_univ, true_and]; exact (hbb j').symm
  by_contra hne0
  have hT : (univ.filter (fun j => a j ≠ 0)).Nonempty := by
    by_contra hT
    apply hne0; funext j
    by_contra hj
    exact hT ⟨j, by simpa using hj⟩
  obtain ⟨j, hj, hmax⟩ := (univ.filter (fun j => a j ≠ 0)).exists_max_image (fun j => (I j).card) hT
  rw [mem_filter] at hj
  have h := hsup j
  rw [← add_sum_erase _ _ (by simp : j ∈ univ.filter (fun j' => I j ⊆ I j'))] at h
  have h0 : ∑ j' ∈ (univ.filter (fun j' => I j ⊆ I j')).erase j, a j' = 0 := by
    apply sum_eq_zero
    intro j' hj'
    rw [mem_erase, mem_filter] at hj'
    by_contra ha
    have hle := hmax j' (by simp [ha])
    have hss : I j ⊂ I j' := ssubset_of_subset_of_ne hj'.2.2 (fun e => hj'.1 (hI e).symm)
    exact absurd (card_lt_card hss) (not_lt.mpr hle)
  rw [h0, add_zero] at h
  exact hj.2 h

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GraphFlows
