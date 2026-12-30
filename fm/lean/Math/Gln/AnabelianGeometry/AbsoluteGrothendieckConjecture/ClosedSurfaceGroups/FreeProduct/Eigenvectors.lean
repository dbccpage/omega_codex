import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeProduct.LinearPart

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.TruncatedMagnusSeries.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem linearPart_mem_eigenvectorSpan_of_equivariant (hT : DerivativeCommutesEquivariant p) (hS : SpanningStatement p) {H : Subgroup (padicInertiaSubgroup p)} {V' V : Type}
    [Group V'] [TopologicalSpace V'] [Group V] [TopologicalSpace V] {ρ' : H →* MulAut V'}
    {ρ : H →* MulAut V} {R' R : ℕ} {b' : Fin R' → (⊤ : Subgroup V')} {b : Fin R → (⊤ : Subgroup V)}
    {μ' : V' → List (Fin R') → ℤ_[p]} {μ : V → List (Fin R) → ℤ_[p]} (hB' : IsFreeProPContinuousAction p H V' ρ' b')
    (hμ' : IsMagnusSeries₂ p b' μ') (hμ : IsMagnusSeries₂ p b μ) (ι : V' →* V) (hι : Continuous ι)
    (heq : ∀ σ d, ρ σ (ι d) = ι (ρ' σ d)) {L : W0 R 2 → W0 R' 2 → ℤ_[p]}
    (hL : ∀ v w, μ (ι v) w.1 = ∑ w', L w w' * μ' v w'.1) {Θ' : W0 R' 2 → W0 R' 2 → ℂ_[p]}
    {Θ : W0 R 2 → W0 R 2 → ℂ_[p]} (hΘ' : Der p ρ' μ' 2 (fun _ => 1) (fun _ => 1) Θ')
    (hΘ : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ) (hK : KK p Θ' = ⊤) (u : W0 R' 2 → ℂ_[p]) :
    seriesLinearPart (linZ p L u) ∈ KK p Θ := by
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_linearPart_linZ p hS hB'.2.2.2.1 hμ' hμ hι hL
  have hle : KK p Θ' ≤ (KK p Θ).comap Λ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, k, hw, rfl⟩
    show Λ (seriesLinearPart w) ∈ KK p Θ
    rw [← hΛ]
    refine Submodule.subset_span ⟨linZ p L w, k, ?_, rfl⟩
    rw [hT H V' ρ' R' b' μ' hμ' H V ρ R μ ι 2 2 L hL (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) Θ Θ' ⟨H, hB'.2.1, le_rfl, le_rfl, fun σ σ' e _ v => by
        obtain rfl : σ = σ' := Subtype.ext e
        simp [heq]⟩ hΘ hΘ' w, hw]
    exact (padicMatrixLinearMap p L).map_smul _ _
  rw [hΛ]
  exact hle (by rw [hK]; trivial)

theorem freeProductEigenvectors_of_parts (hJ : HomActsByPadicMatrix p) (hEX : EX_Cut p) (hT : DerivativeCommutesEquivariant p) (hK : HodgeTateOfEigenvectorSpan p)
    (hS : SpanningStatement p) (hBAS : BasicProperties₂ p) (hLB : DerivativeLeibnizRule p) : EigenvectorsOfFreeProduct p := by
  intro H D1 D2 G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ1 ρ2 f R1 R2 R b1 b2 ρ b j1 j2 t hB1 hB2 hf
    hP h1 h2
  obtain ⟨hB, hc1, hc2, he1, he2, het, hb⟩ := hP
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H G ρ R b hB
  obtain ⟨μ1, hμ1⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H D1 ρ1 R1 b1 hB1
  obtain ⟨μ2, hμ2⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H D2 ρ2 R2 b2 hB2
  have c0 := cocycle_const_one p (ρ := ρ) hB.2.1
  have c1 := cocycle_const_one p (ρ := ρ1) hB.2.1
  have c2 := cocycle_const_one p (ρ := ρ2) hB.2.1
  obtain ⟨Θ, hΘ⟩ := hEX H G ρ R b μ hB hμ 2 _ _ c0 c0
  obtain ⟨Θ1, hΘ1⟩ := hEX H D1 ρ1 R1 b1 μ1 hB1 hμ1 2 _ _ c1 c1
  obtain ⟨Θ2, hΘ2⟩ := hEX H D2 ρ2 R2 b2 μ2 hB2 hμ2 2 _ _ c2 c2
  obtain ⟨L1, hL1⟩ := hJ D1 R1 b1 μ1 hB1.2.2.1 hB1.2.2.2.1 hμ1 G R b μ hμ j1 hc1 2
  obtain ⟨L2, hL2⟩ := hJ D2 R2 b2 μ2 hB2.2.2.1 hB2.2.2.2.1 hμ2 G R b μ hμ j2 hc2 2
  have k1 := linearPart_mem_eigenvectorSpan_of_equivariant p hT hS hB1 hμ1 hμ j1 hc1 he1 hL1 hΘ1 hΘ ((h1 μ1 hμ1).2 Θ1 hΘ1)
  have k2 := linearPart_mem_eigenvectorSpan_of_equivariant p hT hS hB2 hμ2 hμ j2 hc2 he2 hL2 hΘ2 hΘ (h2 μ2 hμ2 Θ2 hΘ2)
  refine hK H G ρ R b μ hB hμ Θ hΘ ?_
  have hF : Coc p ρ (fun σ => j1 (f σ)) := by
    obtain ⟨H1, ho, hle, hc, hm⟩ := hf
    exact ⟨H1, ho, hle, hc1.comp_continuousOn hc, fun σ τ hσ hτ => by
      show j1 (f (σ * τ)) = j1 (f σ) * ρ σ (j1 (f τ))
      rw [hm σ τ hσ hτ, map_mul, he1]⟩
  have kt : seriesLinearPart (mu0 p μ 2 t) ∈ KK p Θ := by
    obtain ⟨Θa, hΘa⟩ := hEX H G ρ R b μ hB hμ 2 _ _ c0 hF
    obtain ⟨Θb, hΘb⟩ := hEX H G ρ R b μ hB hμ 2 _ _ hF c0
    obtain ⟨Θf, hΘf⟩ := hEX H D1 ρ1 R1 b1 μ1 hB1 hμ1 2 _ _ hf c1
    obtain ⟨u, hu0, hu, -⟩ := (h1 μ1 hμ1).1 Θf hΘf
    have hfix : infiniteMatrixMulVec p Θa (mu0 p μ 2 t) = 0 := (hBAS H G ρ R b μ hμ).2.2.1 2 _ _ Θa hΘa t
      (top_near_all p hB.2.1 fun σ => by rw [het]; group)
    have htr : infiniteMatrixMulVec p Θb (linZ p L1 u) = 0 := by
      rw [hT H D1 ρ1 R1 b1 μ1 hμ1 H G ρ R μ j1 2 2 L1 hL1 (fun σ => j1 (f σ)) (fun _ => 1) f
        (fun _ => 1) Θb Θf ⟨H, hB.2.1, le_rfl, le_rfl, fun σ σ' e _ v => by
          obtain rfl : σ = σ' := Subtype.ext e
          simp [he1]⟩ hΘb hΘf u, hu]
      exact (padicMatrixLinearMap p L1).map_zero
    have hx : infiniteMatrixMulVec p Θ (truncMul (mu0 p μ 2 t) (linZ p L1 u)) = 0 := by
      rw [hLB H G ρ R b μ hμ 2 _ _ _ Θa Θb Θ hΘa hΘb hΘ, hfix, htr, zero_truncMul, truncMul_zero, add_zero]
    have hmem : seriesLinearPart (truncMul (mu0 p μ 2 t) (linZ p L1 u)) ∈ KK p Θ :=
      Submodule.subset_span ⟨_, 0, by rw [hx]; simp, rfl⟩
    rw [seriesLinearPart_truncMul, magnusTruncation_emptyWord p hμ, linZ_apply_emptyWord p hS hμ1 hμ hL1, hu0, one_smul, one_smul] at hmem
    exact (Submodule.add_mem_iff_right _ (k1 u)).1 hmem
  have kb : ∀ i, (Pi.single i 1 : Fin R → ℂ_[p]) ∈ KK p Θ := by
    intro i
    rw [← lin1_gen p hμ i]
    rcases hb i with ⟨i', h⟩ | ⟨i', h⟩ | h
    · rw [h, ← padicMatrix_apply_magnusTruncation p hL1]; exact k1 _
    · rw [h, ← padicMatrix_apply_magnusTruncation p hL2]; exact k2 _
    · rw [h]; exact kt
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ i, y i • (Pi.single i 1 : Fin R → ℂ_[p]) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hy]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (kb i)

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
