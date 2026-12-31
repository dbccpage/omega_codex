import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
open AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem cup_exp {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen))
    (μ : V → List (Fin (g * 2)) → ℤ_[p]) (hMag : IsMagnusSeries₂ p (surfaceBasisTop gen) μ) {ψ : V → ℂ_[p]}
    (hc : Continuous ψ) (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) (v : V) :
    ψ v = ∑ i, ψ (surfaceBasisTop gen i : V) * padicIntToComplexPadic p (μ v [i]) :=
  additive_eq_sum_basis_mul_magnus p gen hPicZeroTorsionFree μ hMag (fun u => ψ u) ⟨hc.comp continuous_subtype_val, fun _ _ => ha _ _⟩
    ⟨v, Subgroup.mem_top v⟩

theorem magnus_exists_continuous_cochain_bounding_cup_product {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen))
    (μ : V → List (Fin (g * 2)) → ℤ_[p]) (hMag : IsMagnusSeries₂ p (surfaceBasisTop gen) μ) {ψ ψ' : V → ℂ_[p]}
    (hc : Continuous ψ) (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (hc' : Continuous ψ') (ha' : ∀ u v, ψ' (u * v) = ψ' u + ψ' v) :
    ∃ m : V → ℂ_[p], Continuous m ∧ ∀ u v, m (u * v) = m u + m v + ψ u * ψ' v := by
  refine ⟨fun v => ∑ r, ∑ s, ψ (surfaceBasisTop gen r : V) * ψ' (surfaceBasisTop gen s : V) * padicIntToComplexPadic p (μ v [r, s]), ?_, ?_⟩
  · exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ =>
      continuous_const.mul ((rankOneBaseCp p).ι_cont.comp (hMag.1 [r, s]))
  intro u v
  have hμ2 : ∀ r s, μ (u * v) [r, s] = μ v [r, s] + μ u [r] * μ v [s] + μ u [r, s] := by
    intro r s
    rw [hMag.2.2.1]
    simp [wordSeriesMul, Finset.sum_range_succ, hMag.2.1]
  have key : ∀ r s, ψ (surfaceBasisTop gen r : V) * ψ' (surfaceBasisTop gen s : V) * padicIntToComplexPadic p (μ (u * v) [r, s]) =
      ψ (surfaceBasisTop gen r : V) * ψ' (surfaceBasisTop gen s : V) * padicIntToComplexPadic p (μ u [r, s]) + ψ (surfaceBasisTop gen r : V) * ψ' (surfaceBasisTop gen s : V) * padicIntToComplexPadic p (μ v [r, s]) +
        ψ (surfaceBasisTop gen r : V) * padicIntToComplexPadic p (μ u [r]) * (ψ' (surfaceBasisTop gen s : V) * padicIntToComplexPadic p (μ v [s])) := by
    intro r s
    rw [hμ2]
    simp only [padicIntToComplexPadic, map_add, map_mul]
    ring
  rw [cup_exp p gen hPicZeroTorsionFree μ hMag hc ha u, cup_exp p gen hPicZeroTorsionFree μ hMag hc' ha' v, Finset.sum_mul_sum]
  simp only [key, Finset.sum_add_distrib]

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
