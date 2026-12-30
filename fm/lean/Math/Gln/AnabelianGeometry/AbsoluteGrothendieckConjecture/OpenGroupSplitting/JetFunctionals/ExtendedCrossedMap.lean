import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.DivisibilitySubgroup

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem extendCrossedMap_mul {V W : Subgroup F} (hVW : V ≤ W) {h N : ℕ} (ab : F → Fin h → ℤ_[p])
    (D : F → Fin N → padicIntMvPowerSeries p h) (hD : ∀ v ∈ V, ∀ y ∈ W, D (v * y) = D v + th p (ab v) • D y)
    {v : F} (hv : v ∈ V) (y : F) :
    extendCrossedMap W V D (v * y) = extendCrossedMap W V D v + th p (ab v) • extendCrossedMap W V D y := by
  have hvW := hVW hv
  by_cases hy : y ∈ W
  · simp only [extendCrossedMap, if_pos hy, if_pos hvW, if_pos (W.mul_mem hvW hy)]
    exact hD v hv y hy
  · have hvy : v * y ∉ W := fun e => hy (by simpa using W.mul_mem (W.inv_mem hvW) e)
    simp only [extendCrossedMap, if_neg hy, if_pos hvW, if_neg hvy, rightCosetRepresentative_mul V hv, mul_assoc]
    exact hD v hv _ (hVW (mul_inv_rightCosetRepresentative_mem V y))

theorem isLocallyConstant_extendCrossedMap {V W : Subgroup F} (hVW : V ≤ W) (hVo : IsOpen (V : Set F)) (hWo : IsOpen (W : Set F))
    {h N : ℕ} (D : F → Fin N → padicIntMvPowerSeries p h)
    (hD4 : ∀ (k : ℕ) (i : Fin N), IsLocallyConstant fun y : W => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i))
    (k : ℕ) (i : Fin N) :
    IsLocallyConstant fun y => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (extendCrossedMap W V D y i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have key : ∀ z ∈ W, ∀ᶠ z' in 𝓝 z, z' ∈ W ∧
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D z' i) = Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D z i) := by
    intro z hz
    have ho := hWo.isOpenEmbedding_subtypeVal.isOpenMap _
      ((hD4 k i).isOpen_fiber (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D z i)))
    filter_upwards [ho.mem_nhds ⟨⟨z, hz⟩, rfl, rfl⟩] with z' hz'
    obtain ⟨w, hw, e⟩ := hz'
    subst e
    exact ⟨w.2, hw⟩
  by_cases hy : y ∈ W
  · filter_upwards [key y hy] with z hz
    simp only [extendCrossedMap, if_pos hz.1, if_pos hy]
    exact hz.2
  · have hO : ∀ᶠ z in 𝓝 y, z * y⁻¹ ∈ V :=
      (continuous_mul_const y⁻¹).continuousAt.eventually_mem (hVo.mem_nhds (by simp))
    have hyc : y * (rightCosetRepresentative V y)⁻¹ ∈ V := mul_inv_rightCosetRepresentative_mem V y
    have hg := (continuous_mul_const (rightCosetRepresentative V y)⁻¹).continuousAt.eventually (key _ (hVW hyc))
    filter_upwards [hO, hg] with z hz hz2
    have hzW : z ∉ W := fun e => hy (by simpa [mul_assoc] using W.mul_mem (W.inv_mem (hVW hz)) e)
    have hc : rightCosetRepresentative V z = rightCosetRepresentative V y := by
      have := rightCosetRepresentative_mul V hz y
      rwa [inv_mul_cancel_right] at this
    simp only [extendCrossedMap, if_neg hzW, if_neg hy, hc]
    exact hz2.2
end
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
