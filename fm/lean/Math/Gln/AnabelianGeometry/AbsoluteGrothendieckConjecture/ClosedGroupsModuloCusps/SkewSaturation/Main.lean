import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SkewSaturation.SkewMatrixRegularSequence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SkewSaturation.AugmentationIdeals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SkewSaturation.NormalForms

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br DLe)
noncomputable section

theorem skew_saturation_holds (p : ℕ) [Fact p.Prime] : SkewMatrixWedgeFactorization p := by
  intro CC _ _ _ _ _ io h R β r δ ρ ε hL hli hG hD hδ hρ hdρ hu h0 hne hε h3 hd
  obtain ⟨Ξ, S⟩ := Set_exists hL.1 (fun i => (hL.2 i).2) (fun i => (hG i).1)
  choose U hU hUe using hu
  have hX : ∀ j, ∃ u : Fin R → PS 1 CC, (∀ i, u i ∈ sa_O S) ∧ ∑ i, u i * ρ i = X j := fun j => by
    obtain ⟨u, hu, e⟩ := sa_X_mem_span S.hio S.lin S.pos hli δ hδ j
    refine ⟨fun i => ∑ k, u k * U k i, fun i => (sa_O S).sum_mem fun k _ => (sa_O S).mul_mem (hu k) (hU k i), ?_⟩
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, e]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, hUe]; rfl
  obtain ⟨u, huO, hu⟩ := hX 0
  obtain ⟨v, hvO, hv⟩ := hX 1
  refine sa_alg (sa_O S) (X 0) (X 1) (mvPowerSeries_X_ne_zero₂ 0) (sa_X S 0) (sa_X S 1) (sa_reg S hG hD) ρ
    (fun i => br β (δ i) - 1) u v ε hρ huO hvO (fun i j => (hε i j).1) hu hv hdρ (fun i j => (hε i j).2) h3 hd ?_
  intro c hc A B hA hB e hdA
  refine (sa_M_iff S).1 (sa_mem_M S hG hli hδ hc ?_ fun k => ?_)
  · have h1 : ∀ i, constantCoeff (A i) = constantCoeff c * coeff (Finsupp.single 1 1) (ρ i) := fun i => by
      have := congrArg (coeff (Finsupp.single (1 : Fin (1 + 1)) 1)) (e i)
      rw [map_sub, sa_coeff1, sa_coeff1, sa_coeff1, h0 i, coeff_X, coeff_X, if_pos rfl,
        if_neg (fun h => absurd ((Finsupp.single_left_inj one_ne_zero).1 h) (by decide))] at this
      simpa using this
    have h2 := congrArg (coeff (Finsupp.single (0 : Fin (1 + 1)) 1)) hdA
    rw [map_sum, map_zero] at h2
    have h3 : constantCoeff c * ∑ i, β 0 (δ i) * coeff (Finsupp.single 1 1) (ρ i) = 0 := by
      rw [← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sa_coeff1, h1, map_sub, map_sub, br, constantCoeff_expSeries₃, sa_coeff1_ex, coeff_one,
        if_neg (Finsupp.single_ne_zero.2 one_ne_zero), map_one]
      ring
    exact (mul_eq_zero.1 h3).resolve_right hne
  · rw [← hUe, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm, ← e]
    exact sa_smul _ (hU k i) ((sa_M_iff S).2 ⟨-B i, (sa_O S).neg_mem (hB i), A i, hA i, by ring⟩)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
