import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.DiscRefinement.Basic

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem loop_span (hD : WeightZeroOneDecomposition CC μ0 r) (y : Point CC μ0 r) (Γ : Finset CC) (lam : ℝ) (h0 : 0 < lam)
    (h1 : μ0 ≤ lam) (hs : IsSeparatedPointSet Γ lam) (ha : y.Acts Γ lam) (w : Fin r → y.Ψ) :
    w ∈ Submodule.span y.Ψ (⋃ x ∈ Γ, y.GrowthSpace₂ x lam) := by
  obtain ⟨e, hsum, he⟩ := hD y Γ lam h0 h1 hs ha
  rw [← hsum w]
  exact Submodule.sum_mem _ (fun x hx => Submodule.subset_span (Set.mem_iUnion₂.2 ⟨x, hx, (he x hx).1 w⟩))

theorem loop_far (hD : WeightZeroOneDecomposition CC μ0 r) (y : Point CC μ0 r) (Γ : Finset CC) (lam : ℝ) (h0 : 0 < lam)
    (h1 : μ0 ≤ lam) (hs : IsSeparatedPointSet Γ lam) (ha : y.Acts Γ lam) (p : CC) (hp : ∀ x ∈ Γ, lam < ‖x - p‖)
    (w : Fin r → y.Ψ) (hw : w ∈ y.GrowthSpace₂ p lam) : w = 0 := by
  obtain ⟨e, hsum, he⟩ := hD y Γ lam h0 h1 hs ha
  rw [← hsum w]
  exact Finset.sum_eq_zero (fun x hx => (he x hx).2.2.2.1 p lam le_rfl (hp x hx) w hw)

theorem exists_mem_Gr_ne_zero (hG : GradedOrGrowthStatement CC μ0 r) (y : Point CC μ0 r) (x : CC) (lam : ℝ) (h1 : μ0 ≤ lam)
    (h : y.GrowthSpace₂ x lam ≠ {0}) : ∃ w ∈ y.GrowthSpace₂ x lam, w ≠ 0 := by
  obtain ⟨W, hW⟩ := (hG y).2.1 x lam h1
  by_contra hc
  apply h
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨by rw [← hW]; exact W.zero_mem, fun w hw => ?_⟩
  by_contra hw0
  exact hc ⟨w, hw, hw0⟩

theorem loop_card (hG : GradedOrGrowthStatement CC μ0 r) (hD : WeightZeroOneDecomposition CC μ0 r) (y : Point CC μ0 r) (Γ : Finset CC)
    (lam : ℝ) (h0 : 0 < lam) (h1 : μ0 ≤ lam) (hs : IsSeparatedPointSet Γ lam) (ha : y.Acts Γ lam)
    (hnz : ∀ x ∈ Γ, y.GrowthSpace₂ x lam ≠ {0}) : Γ.card ≤ r := by
  classical
  obtain ⟨e, -, he⟩ := hD y Γ lam h0 h1 hs ha
  have hw : ∀ x : Γ, ∃ w ∈ y.GrowthSpace₂ x lam, w ≠ 0 := fun x => exists_mem_Gr_ne_zero hG y x lam h1 (hnz x x.2)
  choose w hwG hw0 using hw
  have hli : LinearIndependent y.Ψ w := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h2 := congrArg (e i) hg
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h2
    · rw [map_smul, (he i i.2).2.1 _ (hwG i)] at h2
      exact (smul_eq_zero.1 h2).resolve_right (hw0 i)
    · intro j _ hji
      rw [map_smul, (he i i.2).2.2.2.1 j lam le_rfl
        (hs i i.2 j j.2 (fun h => hji (Subtype.ext h.symm))) _ (hwG j), smul_zero]
    · intro h; exact absurd hi h
  have h3 := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fin_fun] at h3

def loop_top (m n : ℕ) : Ix m := ⟨n, fun _ => ⊤, fun _ => Or.inl rfl⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
