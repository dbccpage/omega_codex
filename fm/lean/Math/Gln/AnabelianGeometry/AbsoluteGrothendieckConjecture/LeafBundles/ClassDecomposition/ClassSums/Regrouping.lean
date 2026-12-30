import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.GrowthBasic

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem eq_sum_ite_norm_sub_le_and_eq_zero (N : leafBundle S L Y) {r : ℝ} (hrad : r ∈ admissibleNormRadii Cp p)
    {μ : ℝ} (hμ : 0 ≤ μ) (Cs : Finset Cp) (hsep : ∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → μ < ‖c - c'‖)
    (P : Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hP : ∀ c ∈ Cs, P c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (P c))
    {ι : Type*} (A : Finset ι) (d : ι → Cp) (hd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → μ < ‖d a - d b‖)
    (q : ι → Fin N.B.n → MvPowerSeries (Fin S.g) Cp)
    (hq : ∀ a ∈ A, q a ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r (d a) μ (q a))
    (hsum : ∑ c ∈ Cs, P c = ∑ a ∈ A, q a) :
    (∀ c ∈ Cs, P c = ∑ a ∈ A, if ‖d a - c‖ ≤ μ then q a else 0) ∧
    (∀ a ∈ A, (∀ c ∈ Cs, μ < ‖d a - c‖) → q a = 0) := by
  classical
  set Af := A.filter (fun a => ∀ c ∈ Cs, μ < ‖d a - c‖) with hAf
  set T : Cp → Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
    fun c => ∑ a ∈ A, if ‖d a - c‖ ≤ μ then q a else 0 with hT
  have hTc : ∀ c ∈ Cs, T c ∈ idempotentBundleSections (N.B.e r) r ∧ sectionGrowthLe N r c μ (T c) := by
    intro c _
    refine sectionGrowthLe_sum N hrad A hμ _ fun a ha => ?_
    split_ifs with hcl
    · exact ⟨(hq a ha).1, sectionGrowthLe_change_centre N hrad hcl (hq a ha).1 (hq a ha).2⟩
    · exact ⟨sec_zero_mem _ r, sectionGrowthLe_zero N hrad c μ⟩
  let cen : Cp ⊕ ι → Cp := Sum.elim id d
  let vec : Cp ⊕ ι → Fin N.B.n → MvPowerSeries (Fin S.g) Cp :=
    Sum.elim (fun c => P c - T c) (fun a => -q a)
  have hmemAf : ∀ a ∈ Af, a ∈ A ∧ ∀ c ∈ Cs, μ < ‖d a - c‖ := fun a ha => Finset.mem_filter.1 ha
  have hsep' : ∀ i ∈ Cs.disjSum Af, ∀ j ∈ Cs.disjSum Af, i ≠ j → μ < ‖cen i - cen j‖ := by
    rintro (c | a) hi (c' | b) hj hij
    · exact hsep c (Finset.inl_mem_disjSum.1 hi) c' (Finset.inl_mem_disjSum.1 hj)
        (fun h => hij (congrArg Sum.inl h))
    · have := (hmemAf b (Finset.inr_mem_disjSum.1 hj)).2 c (Finset.inl_mem_disjSum.1 hi)
      simpa [cen, norm_sub_rev] using this
    · exact (hmemAf a (Finset.inr_mem_disjSum.1 hi)).2 c' (Finset.inl_mem_disjSum.1 hj)
    · exact hd a (hmemAf a (Finset.inr_mem_disjSum.1 hi)).1 b
        (hmemAf b (Finset.inr_mem_disjSum.1 hj)).1 (fun h => hij (congrArg Sum.inr h))
  have hvec : ∀ i ∈ Cs.disjSum Af, vec i ∈ idempotentBundleSections (N.B.e r) r := by
    rintro (c | a) hi
    · exact sec_sub_mem (hP c (Finset.inl_mem_disjSum.1 hi)).1
        (hTc c (Finset.inl_mem_disjSum.1 hi)).1
    · exact sec_neg_mem (hq a (hmemAf a (Finset.inr_mem_disjSum.1 hi)).1).1
  have hslow : ∀ i ∈ Cs.disjSum Af, sectionGrowthLe N r (cen i) μ (vec i) := by
    rintro (c | a) hi
    · have hc := Finset.inl_mem_disjSum.1 hi
      show sectionGrowthLe N r c μ (P c - T c)
      rw [sub_eq_add_neg]
      exact sectionGrowthLe_add N hrad hμ (hP c hc).1 (sec_neg_mem (hTc c hc).1) (hP c hc).2
        (sectionGrowthLe_neg N hrad (hTc c hc).1 (hTc c hc).2)
    · have ha := (hmemAf a (Finset.inr_mem_disjSum.1 hi)).1
      exact sectionGrowthLe_neg N hrad (hq a ha).1 (hq a ha).2
  have hcount : ∀ a ∈ A, (∑ c ∈ Cs, if ‖d a - c‖ ≤ μ then q a else 0) +
      (if ∀ c ∈ Cs, μ < ‖d a - c‖ then q a else 0) = q a := by
    intro a ha
    by_cases hf : ∀ c ∈ Cs, μ < ‖d a - c‖
    · rw [if_pos hf, Finset.sum_eq_zero fun c hc => if_neg (not_le.2 (hf c hc)), zero_add]
    · rw [if_neg hf, add_zero]
      have hex : ∃ c0 ∈ Cs, ‖d a - c0‖ ≤ μ := by
        by_contra hne
        push Not at hne
        exact hf hne
      obtain ⟨c0, hc0, hcl0⟩ := hex
      rw [Finset.sum_eq_single c0 (fun c hc hne => if_neg fun hcl => ?_)
        (fun h => absurd hc0 h), if_pos hcl0]
      refine (not_le.2 (hsep c hc c0 hc0 hne)) ?_
      rw [show c - c0 = (d a - c0) - (d a - c) by ring]
      have hu := IsUltrametricDist.norm_add_le_max (d a - c0) (-(d a - c))
      rw [← sub_eq_add_neg, norm_neg] at hu
      exact hu.trans (max_le hcl0 hcl)
  have hsum0 : ∑ i ∈ Cs.disjSum Af, vec i = 0 := by
    rw [Finset.sum_disjSum]
    simp only [vec, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_neg_distrib, hT]
    simp only
    rw [Finset.sum_comm, hAf, Finset.sum_filter]
    rw [← sub_eq_add_neg, sub_sub, ← Finset.sum_add_distrib, Finset.sum_congr rfl hcount, sub_self]
  have h0 := uniq_slow N hrad (Cs.disjSum Af) cen hμ hsep' vec hvec hslow hsum0
  refine ⟨fun c hc => ?_, fun a ha hfar => ?_⟩
  · have := h0 (Sum.inl c) (Finset.inl_mem_disjSum.2 hc)
    exact sub_eq_zero.1 this
  · have := h0 (Sum.inr a) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨ha, hfar⟩))
    exact neg_eq_zero.1 this

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
