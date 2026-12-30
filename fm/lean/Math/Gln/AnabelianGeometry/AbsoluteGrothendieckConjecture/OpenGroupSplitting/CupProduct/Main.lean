import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.WeightZeroVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.MagnusCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.AlternatingForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps

variable {p : ℕ} [Fact p.Prime]

theorem cup_main (hT : TateTwistNoInvariants p) (H1 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (ρ : H1 →* MulAut V) (g : ℕ) (α β : Fin g → V) (y : Fin 1 → V) (hM : MarkedGaloisHypotheses p H1 V ρ α β y)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hle : H ≤ H1)
    (hsp : ∀ φ : V → ℂ_[p], Continuous φ → (∀ u v, φ (u * v) = φ u + φ v) →
      φ ∈ Submodule.span ℂ_[p] {ψ : V → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧
        ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H → ∀ v, ψ (ρ σ v) = (σ : padicInertiaSubgroup p) • ψ v}) : False := by
  obtain ⟨hG, hMS, hMk⟩ := hM
  have hp2 : p ≠ 2 := hG.1
  have hg : 0 < g := by have := hMS.2.1; omega
  have hF := cup_free p α β y hMS
  have hBH : AbsoluteGrothendieck.MagnusFoxCusps.Top.IsFreeProPContinuousAction p H1 V ρ (surfaceBasisTop (gn α β)) :=
    ⟨hG.1, hG.2.1, hG.2.2.1, hF, hG.2.2.2.2.1⟩
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H1 V ρ _ _ hBH
  have hBS := cup_B_span α β {ψ : V → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧
      ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H → ∀ v, ψ (ρ σ v) = (σ : padicInertiaSubgroup p) • ψ v} (fun ψ hψ ψ' hψ' => by
    obtain ⟨hc, ha, hw⟩ := hψ
    obtain ⟨hc', ha', hw'⟩ := hψ'
    obtain ⟨m, hmc, hm⟩ := magnus_exists_continuous_cochain_bounding_cup_product p (gn α β) hF μ hμ hc ha hc' ha'
    exact cup_wt hT hp2 ρ α β y hMS.2.2.1 hMk hH hle hc hc' hmc ha ha' hm hw hw')
  have hΦc : ∀ j, Continuous fun v => padicIntToComplexPadic p (μ v [j]) := fun j =>
    (rankOneBaseCp p).ι_cont.comp (hμ.1 [j])
  have hΦa : ∀ j u v, padicIntToComplexPadic p (μ (u * v) [j]) = padicIntToComplexPadic p (μ u [j]) + padicIntToComplexPadic p (μ v [j]) := by
    intro j u v
    simp only [hμ.2.2.1, wordSeriesMul_singleton, hμ.2.1, one_mul, mul_one, padicIntToComplexPadic, map_add]
    ring
  have hval : ∀ (k j : Fin (g * 2)), padicIntToComplexPadic p (μ (surfaceBasisTop (gn α β) k : V) [j]) =
      if j = k then 1 else 0 := by
    intro k j
    rw [hμ.2.2.2 k]
    by_cases hjk : j = k
    · subst hjk; simp [wordSeriesOnePlusX]
    · simp [wordSeriesOnePlusX, hjk]
  have hαb : ∀ i, α i = (surfaceBasisTop (gn α β) (finProdFinEquiv (i, 0)) : V) := fun i => by
    simp [surfaceBasisTop, gn]
  have hβb : ∀ i, β i = (surfaceBasisTop (gn α β) (finProdFinEquiv (i, 1)) : V) := fun i => by
    simp [surfaceBasisTop, gn]
  set i0 : Fin g := ⟨0, hg⟩
  have h0 := hBS _ (hsp _ (hΦc (finProdFinEquiv (i0, 0))) (hΦa _))
    _ (hsp _ (hΦc (finProdFinEquiv (i0, 1))) (hΦa _))
  have h1 : cup_B α β (fun v => padicIntToComplexPadic p (μ v [finProdFinEquiv (i0, 0)]))
      (fun v => padicIntToComplexPadic p (μ v [finProdFinEquiv (i0, 1)])) = 1 := by
    simp only [cup_B, hαb, hβb, hval, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    simp
  rw [h1] at h0
  exact one_ne_zero h0

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
