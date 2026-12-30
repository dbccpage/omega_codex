import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs


namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  Filter Topology

theorem wordMatrixIntegralCocycle_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : WordMatrixIntegralCocycleAtEveryPrime p := by
  intro hP H0 F _ _ _ _ _ _ ρ R b μ hB hM K _ _ _ ι c hiso hcs hι hfix hc0 hc1
  have h0 := hP.1
  have hPr := hB.2.2.1
  have hF := hB.2.2.2.1
  have hA := hB.2.2.2.2
  refine ⟨fun σ hσ => ⟨⟨⟨1, fun w w' => ?_⟩, fun j => ?_⟩, fun w w' => ?_⟩, fun σ hσ τ hτ => ?_, ?_⟩
  · rw [scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ σ hσ]
    exact co_E_le1 p ι c ρ b μ h0 hM hiso hι hc0 hc1 _ w w'
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hMε⟩ := exists_pow_lt_of_lt_one hε hc1
    rw [Filter.eventually_cofinite]
    refine (List.finite_length_le (α := Fin R) (n := j.length + M)).subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq] at hw ⊢
    by_contra hlen
    apply hw
    rw [dist_zero_right, scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ σ hσ]
    calc _ ≤ ‖c‖ ^ (w.length - j.length) := co_E_le p ι c ρ b μ h0 hM hiso hι hc0 _ w j
      _ ≤ ‖c‖ ^ M := pow_le_pow_of_le_one (norm_nonneg _) hc1.le (by omega)
      _ < ε := hMε
  · rw [scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ σ hσ]
    exact co_E_le1 p ι c ρ b μ h0 hM hiso hι hc0 hc1 _ w w'
  · funext i j
    simp only [tsumMatrixMul]
    rw [scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ (σ * τ) (H0.mul_mem hσ hτ)]
    have e : (⟨σ * τ, H0.mul_mem hσ hτ⟩ : H0) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
    rw [e, co_E_mul p ι c ρ b μ hP hPr hF hM hA hiso hfix hc0]
    set S := (List.finite_length_le (α := Fin R) (n := i.length)).toFinset
    have hS : ∀ k, k ∈ S ↔ k.length ≤ i.length := fun k => by simp [S]
    have hf : ∀ k ∉ S, ScaledWordBasisMatrix p ι c ρ b μ σ i k * σ • ScaledWordBasisMatrix p ι c ρ b μ τ k j = 0 := by
      intro k hk
      rw [hS, not_le] at hk
      rw [scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ σ hσ, co_E, co_A_lt p h0 hM _ i k hk]
      simp
    calc _ = ∑ k : W0 R i.length, ScaledWordBasisMatrix p ι c ρ b μ σ i k.1 * σ • ScaledWordBasisMatrix p ι c ρ b μ τ k.1 j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ σ hσ, scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ τ hτ]
      _ = ∑ k ∈ S, ScaledWordBasisMatrix p ι c ρ b μ σ i k * σ • ScaledWordBasisMatrix p ι c ρ b μ τ k j :=
          (Finset.sum_subtype S hS (fun k => ScaledWordBasisMatrix p ι c ρ b μ σ i k * σ • ScaledWordBasisMatrix p ι c ρ b μ τ k j)).symm
      _ = _ := (tsum_eq_sum hf).symm
  · rw [nhdsWithin_eq_map_subtype_coe H0.one_mem, tendsto_map'_iff]
    have t := co_E_lim p ι c ρ b μ h0 hM hA hiso hcs hι hc0 hc1
    refine Tendsto.congr (fun σ => ?_) t
    simp only [Function.comp]
    congr 1
    funext w w'
    rw [Pi.sub_apply, Pi.sub_apply, scaledWordBasisMatrix_eq_of_mem p ι c ρ b μ σ σ.2]
    simp only [infiniteIdentityMatrix, co_d]
    congr

end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
