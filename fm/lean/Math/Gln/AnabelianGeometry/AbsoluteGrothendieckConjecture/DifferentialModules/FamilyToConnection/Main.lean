import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.FirstDisc

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

theorem familyBoundAndSplitting_of_actionOnCurveDatum (p : ℕ) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    (μ0 : ℝ) (m k r : ℕ) (hAct : ActionOnCurveDatum CC μ0 r) (hIn : OneVariableSeriesInclusion CC m) : FamilyBoundAndSplitting p CC μ0 m k r := by
  intro S W hC
  refine ⟨fun _ hB => ?_, fun μ hs => ?_⟩
  · obtain ⟨la, hla, h⟩ := hB
    refine ⟨max la μ0 + 1, by positivity, fun z hz => ?_⟩
    obtain ⟨K, hK⟩ := h z.n
    exact acts_zero_of_Ab_na_iterate W.toTw0 z hAct hC (W.frame z) hla (K := K) (by rw [hz]; exact hK)
  · obtain ⟨Γ, a0, n2, h⟩ := hs
    exact ⟨Γ, a0, n2, fun n a ho ha hn =>
      Ab_pol_of_PLe W.toTw0 ⟨n, a, ho⟩ hIn hC (W.frame _) Γ μ (h ⟨n, a, ho⟩ ha hn)⟩

theorem connection_of_pointFamilyModulesExist (p : ℕ) [Fact p.Prime] (hS : FamilySplitting₂)
    (hT0 : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
      [CharZero CC] (μ0 : ℝ) (m k r : ℕ), ThirdAuxiliaryStatement p CC μ0 m k r)
    (hT1 : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
      [CharZero CC] (μ0 : ℝ) (m k r : ℕ), PointFamilySubfieldsExist p CC μ0 m k r)
    (hT2 : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
      [CharZero CC] (μ0 : ℝ) (m k r : ℕ), TowerFieldIsUnionOfCurveFields p CC μ0 m k r)
    (hT3 : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
      [CharZero CC] (μ0 : ℝ) (m k r : ℕ), PointFamilyModulesExist p CC μ0 m k r)
    (hTI : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
      [CharZero CC] (μ0 : ℝ) (m k r : ℕ), AuxiliaryStatement₂ p CC μ0 m k r)
    (hTB : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [IsAlgClosed CC]
      [CharZero CC] (μ0 : ℝ) (m k r : ℕ), FamilyBoundAndSplitting p CC μ0 m k r) :
    ProductGroupConnectionSplitting p := by
  intro CC _ _ _ _ _ μ0 μ m k r S hp h0 hμ hC hB hL hIP
  obtain ⟨W0⟩ := hT0 CC μ0 m k r S
  obtain ⟨W1, -⟩ := hT1 CC μ0 m k r S W0
  obtain ⟨W2, -⟩ := hT2 CC μ0 m k r S W1
  obtain ⟨W3, -⟩ := hT3 CC μ0 m k r S W2 hC hL
  have hb := hTB CC μ0 m k r S W3 hC
  exact hb.2 μ (hS CC μ0 μ r m W3.fam h0 hμ (hb.1 h0 hB) (hTI CC μ0 m k r S W3 hp hIP))

end
end AbsoluteGrothendieck.DifferentialModuleFamily
