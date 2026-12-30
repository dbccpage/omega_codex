import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Basic

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

theorem regroup_cls {V : Type*} [AddCommGroup V] (h0 : (0 : Cp) ∈ leafClassLattice S)
    (hsub : ∀ a ∈ leafClassLattice S, ∀ b ∈ leafClassLattice S, a - b ∈ leafClassLattice S) {μ μ' : ℝ} (hle : μ' ≤ μ)
    {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') (lam : ι → Cp) (lam' : ι' → Cp)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ < ‖lam i - lam j‖) (u : ι → V) (u' : ι' → V)
    (ha : ∀ i ∈ s, u i = ∑ i' ∈ s'.filter (fun i' => ‖lam' i' - lam i‖ ≤ μ), u' i')
    (hb : ∀ i' ∈ s', (∀ i ∈ s, μ < ‖lam' i' - lam i‖) → u' i' = 0) (R' : Finset Cp)
    (hR' : ∀ i' ∈ s', ∃ c' ∈ R', congrModDisc S μ' (lam' i') c' ∧
      ∀ y ∈ R', congrModDisc S μ' (lam' i') y → y = c') (c : Cp) :
    ∑ i ∈ s.filter (fun i => congrModDisc S μ (lam i) c), u i =
      ∑ c' ∈ R'.filter (fun c' => congrModDisc S μ c' c),
        ∑ i' ∈ s'.filter (fun i' => congrModDisc S μ' (lam' i') c'), u' i' := by
  have hplain : ∀ a b : Cp, ‖a - b‖ ≤ μ → congrModDisc S μ a b := fun a b h => ⟨0, h0, by simpa using h⟩
  have huniq : ∀ i', ∀ i ∈ s, ∀ j ∈ s, ‖lam' i' - lam i‖ ≤ μ → ‖lam' i' - lam j‖ ≤ μ → i = j := by
    intro i' i hi j hj h1 h2
    by_contra hne
    have h3 := hsep i hi j hj hne
    have h4 : ‖lam i - lam j‖ ≤ μ := by
      have e : lam i - lam j = (lam' i' - lam j) + -(lam' i' - lam i) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rw [norm_neg]; exact h1))
    linarith
  have hT1 : ∑ i ∈ s.filter (fun i => congrModDisc S μ (lam i) c), u i =
      ∑ i' ∈ s', if congrModDisc S μ (lam' i') c then u' i' else 0 := by
    rw [Finset.sum_congr rfl fun i hi => ha i (Finset.mem_filter.1 hi).1]
    simp only [Finset.sum_filter (s := s')]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' hi' => ?_
    by_cases hex : ∃ i ∈ s, congrModDisc S μ (lam i) c ∧ ‖lam' i' - lam i‖ ≤ μ
    · obtain ⟨i₀, hi₀, hP, hQ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_filter.2 ⟨hi₀, hP⟩), if_pos hQ,
        if_pos (congrModDisc_trans₂ h0 hsub (hplain _ _ hQ) hP)]
      intro j hj hne
      rw [if_neg]
      intro hQj
      exact hne (huniq i' j (Finset.mem_filter.1 hj).1 i₀ hi₀ hQj hQ)
    · rw [Finset.sum_eq_zero]
      · by_cases hn : congrModDisc S μ (lam' i') c
        · rw [if_pos hn]
          symm
          refine hb i' hi' fun i hi => ?_
          by_contra hle'
          exact hex ⟨i, hi, congrModDisc_trans₂ h0 hsub
            (congrModDisc_symm₂ h0 hsub (hplain _ _ (not_lt.1 hle'))) hn, not_lt.1 hle'⟩
        · rw [if_neg hn]
      · intro i hi
        rw [if_neg]
        exact fun hQ => hex ⟨i, (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2, hQ⟩
  have hT2 : ∑ c' ∈ R'.filter (fun c' => congrModDisc S μ c' c),
      ∑ i' ∈ s'.filter (fun i' => congrModDisc S μ' (lam' i') c'), u' i' =
      ∑ i' ∈ s', if congrModDisc S μ (lam' i') c then u' i' else 0 := by
    simp only [Finset.sum_filter (s := s')]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' hi' => ?_
    obtain ⟨c₀, hc₀, hn₀, hu₀⟩ := hR' i' hi'
    have hiff : congrModDisc S μ c₀ c ↔ congrModDisc S μ (lam' i') c :=
      ⟨fun h => congrModDisc_trans₂ h0 hsub (congrModDisc_mono hle hn₀) h,
        fun h => congrModDisc_trans₂ h0 hsub (congrModDisc_symm₂ h0 hsub (congrModDisc_mono hle hn₀)) h⟩
    by_cases hc : congrModDisc S μ c₀ c
    · rw [Finset.sum_eq_single_of_mem c₀ (Finset.mem_filter.2 ⟨hc₀, hc⟩), if_pos hn₀,
        if_pos (hiff.1 hc)]
      intro y hy hne
      rw [if_neg]
      exact fun hy' => hne (hu₀ y (Finset.mem_filter.1 hy).1 hy')
    · rw [Finset.sum_eq_zero, if_neg (fun h => hc (hiff.2 h))]
      intro y hy
      rw [if_neg]
      intro hy'
      have := hu₀ y (Finset.mem_filter.1 hy).1 hy'
      subst this
      exact hc (Finset.mem_filter.1 hy).2
  rw [hT1, hT2]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
