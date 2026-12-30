import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace LaminarTelescoping
open NestedConfigurationExpansion
open Classical

variable {I : Type}

lemma laminar_sum_telescope {L : List (Set I)} (hL : Lam L) (b : PlaneConfiguration I) (i : I) : F L (cf L b) 1 i = b.1 i := by
  have hF : F L (cf L b) 1 i = ∑ A ∈ (nd L).filter (i ∈ ·), cf L b A i := by
    unfold F; refine Finset.sum_congr rfl (fun A _ => ?_)
    simp [scale₃]
  rw [hF]
  set T := (nd L).filter (i ∈ ·) with hTdef
  have hmemT : ∀ A, A ∈ T ↔ A ∈ nd L ∧ i ∈ A := fun A => by rw [hTdef, Finset.mem_filter]
  have huT : Set.univ ∈ T := (hmemT _).2 ⟨mem_nodes_iff.2 (Or.inl rfl), trivial⟩
  have hch : ∀ x ∈ T, ∀ y ∈ T, x ≤ y ∨ y ≤ x := fun x hx y hy =>
    subset_or_subset_of_mem_nodes hL ((hmemT x).1 hx).1 ((hmemT y).1 hy).1 ((hmemT x).1 hx).2 ((hmemT y).1 hy).2
  obtain ⟨m, hm, hmin⟩ := chain_min T ⟨_, huT⟩ hch
  have hm0 : ¬ ∃ B ∈ L, B ⊂ m ∧ i ∈ B := by
    rintro ⟨B, hB, hBm, hiB⟩
    exact hBm.2 (hmin B ((hmemT B).2 ⟨mem_nodes_iff.2 (Or.inr hB), hiB⟩))
  have hin : ∀ A ∈ T, A ≠ m → ∃ B ∈ L, B ⊂ A ∧ i ∈ B := by
    intro A hA hAm
    have hmA : m ⊆ A := hmin A hA
    have hmA' : m ⊂ A := ⟨hmA, fun h => hAm (Set.Subset.antisymm h hmA)⟩
    refine ⟨m, ?_, hmA', ((hmemT m).1 hm).2⟩
    rcases mem_nodes_iff.1 ((hmemT m).1 hm).1 with h | h
    · rw [h] at hmA'; exact (hmA'.2 (Set.subset_univ A)).elim
    · exact h
  have hL' : ∀ A ∈ T, A ≠ Set.univ → A ∈ L := fun A hA hAu => by
    rcases mem_nodes_iff.1 ((hmemT A).1 hA).1 with h | h
    · exact (hAu h).elim
    · exact h
  have hne : ∀ A ∈ T, ∀ A' ∈ T, A ≠ m → A ⊂ A' → Kid L A i ≠ Kid L A' i := by
    intro A hA A' hA' hAm hAA' heq
    have hAu : A ≠ Set.univ := fun h => by rw [h] at hAA'; exact hAA'.2 (Set.subset_univ _)
    have h1 : A ⊆ Kid L A' i := subset_child (hL' A hA hAu) hAA' ((hmemT A).1 hA).2
    have h2 := (child_mem hL (hin A hA hAm)).2.1
    rw [← heq] at h1
    exact h2.2 h1
  have hsplit : ∀ A, cf L b A i = b.1 (rp (Kid L A i) i) -
      (if A = Set.univ then 0 else b.1 (rp A i)) := fun A => rfl
  simp only [hsplit, Finset.sum_sub_distrib]
  have hsum2 : ∑ A ∈ T, (if A = Set.univ then (0:ℂ) else b.1 (rp A i)) =
      ∑ A ∈ T.erase Set.univ, b.1 (rp A i) := by
    rw [← Finset.add_sum_erase T _ huT, if_pos rfl, zero_add]
    refine Finset.sum_congr rfl (fun A hA => ?_)
    rw [if_neg (Finset.ne_of_mem_erase hA)]
  have hsum1 : ∑ A ∈ T, b.1 (rp (Kid L A i) i) = b.1 i + ∑ A ∈ T.erase Set.univ, b.1 (rp A i) := by
    rw [← Finset.add_sum_erase T _ hm, child_eq_singleton hm0]
    congr 1
    · rw [show rp ({i} : Set I) i = i from Set.mem_singleton_iff.1 (representative_mem (Set.mem_singleton i))]
    · refine Finset.sum_nbij (fun A => Kid L A i) ?_ ?_ ?_ ?_
      · intro A hA
        have hA' := Finset.mem_erase.1 hA
        obtain ⟨hK1, hK2, hK3⟩ := child_mem hL (hin A hA'.2 hA'.1)
        refine Finset.mem_erase.2 ⟨fun h => ?_, (hmemT _).2 ⟨mem_nodes_iff.2 (Or.inr hK1), hK3⟩⟩
        rw [h] at hK2; exact hK2.2 (Set.subset_univ _)
      · intro A hA A' hA' heq
        have hA1 := Finset.mem_erase.1 (Finset.mem_coe.1 hA)
        have hA2 := Finset.mem_erase.1 (Finset.mem_coe.1 hA')
        by_contra hAA
        rcases hch A hA1.2 A' hA2.2 with h | h
        · exact hne A hA1.2 A' hA2.2 hA1.1 ⟨h, fun h' => hAA (Set.Subset.antisymm h h')⟩ heq
        · exact hne A' hA2.2 A hA1.2 hA2.1 ⟨h, fun h' => hAA (Set.Subset.antisymm h' h)⟩ heq.symm
      · intro C hC
        have hC' := Finset.mem_erase.1 (Finset.mem_coe.1 hC)
        have hCL : C ∈ L := hL' C hC'.2 hC'.1
        have hiC : i ∈ C := ((hmemT C).1 hC'.2).2
        obtain ⟨A, hA, hAmin⟩ := chain_min (T.filter (C ⊂ ·))
          ⟨Set.univ, Finset.mem_filter.2 ⟨huT, Set.subset_univ _,
            fun h => hC'.1 (Set.univ_subset_iff.1 h)⟩⟩
          (fun x hx y hy => hch x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1)
        have hA' := Finset.mem_filter.1 hA
        have hAm : A ≠ m := by
          intro h; rw [h] at hA'
          exact hA'.2.2 (hmin C hC'.2)
        refine ⟨A, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hAm, hA'.1⟩), ?_⟩
        obtain ⟨hK1, hK2, hK3⟩ := child_mem hL (hin A hA'.1 hAm)
        have hCK : C ⊆ Kid L A i := subset_child hCL hA'.2 hiC
        show Kid L A i = C
        refine Set.Subset.antisymm ?_ hCK
        by_contra hKC
        have hU : Kid L A i ∈ T.filter (C ⊂ ·) :=
          Finset.mem_filter.2 ⟨(hmemT _).2 ⟨mem_nodes_iff.2 (Or.inr hK1), hK3⟩, hCK, hKC⟩
        exact hK2.2 (hAmin _ hU)
      · intro A _; rfl
  rw [hsum1, hsum2]; ring

end LaminarTelescoping
end PadicSections.GrothendieckTeichmullerTheory
