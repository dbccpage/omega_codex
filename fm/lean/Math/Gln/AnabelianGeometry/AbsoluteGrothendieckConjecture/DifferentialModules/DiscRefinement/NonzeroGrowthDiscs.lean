import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.DiscRefinement.CardinalityBound

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {r m : ℕ}

theorem loop_prune (hG : GradedOrGrowthStatement CC μ0 r) (hA : ActionOnCurveDatum CC μ0 r) (hD : WeightZeroOneDecomposition CC μ0 r)
    (hU : TransferStatement CC μ0 r) (S : Fam CC μ0 r m) (Γ Γ1 : Finset CC) (lam lam' ρ L : ℝ) (A : Fin m → ℕ) (N : ℕ)
    (h0 : 0 < lam) (h1 : μ0 ≤ lam) (hs : IsSeparatedPointSet Γ lam) (hst : S.Stage Γ lam A N) (hρ0 : 0 ≤ ρ) (hρ1 : μ0 ≤ ρ)
    (hρ : ρ < lam') (hL : lam' ≤ L)
    (hsp : ∀ z : Ix m, (∀ i, (A i : ℕ∞) ≤ z.a i) → N ≤ z.n → ∀ x ∈ Γ, ∀ w ∈ (S.pt z).GrowthSpace₂ x lam,
      w ∈ Submodule.span (S.pt z).Ψ (⋃ p ∈ {p : CC | p ∈ Γ1 ∧ ‖p - x‖ ≤ L}, (S.pt z).GrowthSpace₂ p ρ)) :
    ∃ Γ' : Finset CC, IsSeparatedPointSet Γ' lam' ∧ S.Stage Γ' lam' A N ∧
      (∀ γ ∈ Γ', (S.pt (loop_top m N)).GrowthSpace₂ γ lam' ≠ {0}) ∧
      ∀ x ∈ Γ, (S.pt (loop_top m N)).GrowthSpace₂ x lam ≠ {0} → ∃ γ ∈ Γ', ‖γ - x‖ ≤ L := by
  classical
  have hl0 : 0 < lam' := lt_of_le_of_lt hρ0 hρ
  have hl1 : μ0 ≤ lam' := hρ1.trans hρ.le
  obtain ⟨Γ2, -, hsep2, hcov⟩ := loop_sep_sub Γ1 lam' hl0.le
  have ht1 : ∀ i, (A i : ℕ∞) ≤ (loop_top m N).a i := fun i => le_top
  have ht2 : N ≤ (loop_top m N).n := le_rfl
  have span1 : ∀ z : Ix m, (∀ i, (A i : ℕ∞) ≤ z.a i) → N ≤ z.n → ∀ W : Submodule (S.pt z).Ψ (Fin r → (S.pt z).Ψ),
      (∀ p ∈ Γ1, ∀ t ∈ (S.pt z).GrowthSpace₂ p ρ, t ∈ W) → ∀ w, w ∈ W := by
    intro z hz hn W hW w
    refine (Submodule.span_le.2 ?_ : _ ≤ W) (loop_span hD (S.pt z) Γ lam h0 h1 hs (hst z hz hn) w)
    intro t ht
    obtain ⟨x, hx, ht⟩ := Set.mem_iUnion₂.1 ht
    refine (Submodule.span_le.2 ?_ : _ ≤ W) (hsp z hz hn x hx t ht)
    intro u hu
    obtain ⟨p, hp, hu⟩ := Set.mem_iUnion₂.1 hu
    exact hW p hp.1 u hu
  have hst2 : S.Stage Γ2 lam' A N := fun z hz hn =>
    (hA (S.pt z)).1 Γ1 Γ2 lam' lam' hl0 le_rfl hcov ((hA (S.pt z)).2 Γ1 ρ lam' hρ1 hρ
      (span1 z hz hn _ fun p hp t ht => Submodule.subset_span (Set.mem_iUnion₂.2 ⟨p, hp, ht⟩)))
  set Γ' := Γ2.filter (fun γ => (S.pt (loop_top m N)).GrowthSpace₂ γ lam' ≠ {0}) with hΓ'
  have hzero : ∀ z : Ix m, (∀ i, (A i : ℕ∞) ≤ z.a i) → N ≤ z.n → ∀ p ∈ Γ1, (¬ ∃ γ ∈ Γ', ‖p - γ‖ ≤ lam') →
      ∀ t ∈ (S.pt z).GrowthSpace₂ p ρ, t = 0 := by
    intro z hz hn p hp hno t ht
    obtain ⟨γ, hγ, hd⟩ := hcov p hp
    have h2 : (S.pt (loop_top m N)).GrowthSpace₂ γ lam' = {0} := by
      by_contra h3
      exact hno ⟨γ, Finset.mem_filter.2 ⟨hγ, h3⟩, hd⟩
    have h3 := ((hU m S Γ2 lam' hl0 hl1).2 A N hsep2 hst2 γ hγ z (loop_top m N) hz hn ht1 ht2).2 h2
    have h4 := (hG (S.pt z)).2.2.1 p γ ρ lam' hρ0 hρ.le hd ht
    rw [h3] at h4
    exact h4
  refine ⟨Γ', fun x hx x' hx' => hsep2 x (Finset.mem_filter.1 hx).1 x' (Finset.mem_filter.1 hx').1, ?_,
    fun γ hγ => (Finset.mem_filter.1 hγ).2, ?_⟩
  · intro z hz hn
    refine (hA (S.pt z)).1 (Γ1.filter fun p => ∃ γ ∈ Γ', ‖p - γ‖ ≤ lam') Γ' lam' lam' hl0 le_rfl
      (fun p hp => (Finset.mem_filter.1 hp).2) ((hA (S.pt z)).2 _ ρ lam' hρ1 hρ
      (span1 z hz hn _ fun p hp t ht => ?_))
    by_cases h : ∃ γ ∈ Γ', ‖p - γ‖ ≤ lam'
    · exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, h⟩, ht⟩)
    · rw [hzero z hz hn p hp h t ht]; exact Submodule.zero_mem _
  · intro x hx hnz
    by_contra hno
    obtain ⟨w, hw, hw0⟩ := exists_mem_Gr_ne_zero hG _ x lam h1 hnz
    refine hw0 ((Submodule.mem_bot _).1 ((Submodule.span_le.2 ?_ : _ ≤ ⊥) (hsp _ ht1 ht2 x hx w hw)))
    intro u hu
    obtain ⟨p, hp, hu⟩ := Set.mem_iUnion₂.1 hu
    rw [hzero _ ht1 ht2 p hp.1 ?_ u hu]
    · exact Submodule.zero_mem _
    · rintro ⟨γ, hγ, hd⟩
      refine hno ⟨γ, hγ, (loop_tri γ p x).trans (max_le ?_ hp.2)⟩
      rw [norm_sub_rev]; exact hd.trans hL

end
end AbsoluteGrothendieck.DifferentialModuleFamily
