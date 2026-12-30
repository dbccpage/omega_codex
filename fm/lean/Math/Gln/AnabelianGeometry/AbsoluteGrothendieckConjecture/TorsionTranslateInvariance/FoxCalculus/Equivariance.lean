import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.CrossedMapNaturality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.SubstitutionBaseChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction

namespace AbsoluteGrothendieck.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V V' : Subgroup F} {h h' R R' : ℕ} {act : OpenInertiaAction p h} {act' : OpenInertiaAction p h'}
  {ab : F → Fin h → ℤ_[p]} {ab' : F → Fin h' → ℤ_[p]} {b : Fin R → V} {b' : Fin R' → V'}
  {D : F → Fin R → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {D' : F → Fin R' → padicIntMvPowerSeries p h'} {U' : padicInertiaSubgroup p → Matrix (Fin R') (Fin R') (padicIntMvPowerSeries p h')}

theorem semilinear_mulVec_apply {N : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (x : Fin N → padicIntMvPowerSeries p h) (r : Fin N) :
    auxiliaryActionDatum p act U σ x r = ∑ s, U σ r s * openActionSubst p act σ (x s) := rfl

theorem foxMatrix_intertwines (hF : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U)
    (hF' : IsFoxDerivationMatrix (R := R') (m := 0) p ρ V' V' act' ab' b' Fin.elim0 D' U') (hP' : Pair p ρ V' act' ab')
    (hle : V' ≤ V) (M : Fin h' → Fin h → ℤ_[p])
    (hN : ∀ y ∈ V', ∀ r, D y r = ∑ l, D (b' l) r * binomialSubstRingHom M (D' y l))
    (τ : H0) (hτ : (τ : padicInertiaSubgroup p) ∈ act.G) (hτ' : (τ : padicInertiaSubgroup p) ∈ act'.G) (r : Fin R) (l : Fin R') :
    ∑ l', D (b' l') r * binomialSubstRingHom M (U' τ l' l) = ∑ s, U τ r s * openActionSubst p act τ (D (b' l) s) := by
  have hy : ρ τ (b' l : F) ∈ V' := (hP'.2.1 τ hτ' _).2 (b' l).2
  have e1 : D' (ρ τ (b' l : F)) = fun i => U' τ i l := by
    rw [hF'.2.2.2.2 τ hτ' _ (b' l).2]
    have e2 : D' (b' l : F) = Pi.single l 1 := hF'.2.1 l
    rw [e2]
    exact omv_single_eq_column act' U' τ l
  have e3 := hN _ hy r
  rw [e1] at e3
  rw [← e3, hF.2.2.2.2 τ hτ _ (hle (b' l).2)]
  rfl

theorem foxMatrix_intertwines_padicComplex (hF : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U)
    (hF' : IsFoxDerivationMatrix (R := R') (m := 0) p ρ V' V' act' ab' b' Fin.elim0 D' U') (hP' : Pair p ρ V' act' ab')
    (hle : V' ≤ V) (M : Fin h' → Fin h → ℤ_[p])
    (hN : ∀ y ∈ V', ∀ r, D y r = ∑ l, D (b' l) r * binomialSubstRingHom M (D' y l))
    (τ : H0) (hτ : (τ : padicInertiaSubgroup p) ∈ act.G) (hτ' : (τ : padicInertiaSubgroup p) ∈ act'.G) :
    (Matrix.of fun r l => D (b' l) r).map (MvPowerSeries.map (rankOneBaseCp p).ι) *
        ((U' τ).map (psh p M)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
      cocycleOverPadicComplex p U τ * ((Matrix.of fun r l => D (b' l) r).map (MvPowerSeries.map (rankOneBaseCp p).ι)).map
        (semilinearSeriesAction₂ p act τ) := by
  refine Matrix.ext fun r l => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, cocycleOverPadicComplex, AbsoluteGrothendieck.SenSplittingMarkedGroup.O.semilinearSeriesAction_map_iota]
  have e := congrArg (MvPowerSeries.map (rankOneBaseCp p).ι) (foxMatrix_intertwines hF hF' hP' hle M hN τ hτ hτ' r l)
  simp only [map_sum, map_mul] at e
  rw [← e]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [show psh p M (U' τ l' l) = binomialSubstRingHom M (U' τ l' l) from (binomialSubstRingHom_apply M _).symm]
end

end
end AbsoluteGrothendieck.W72.Fox
