import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.PullbackEulerOperator


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}
    (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
    {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]} {m : ℕ}

def translatePullbackIntegralHom (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) : padicIntMvPowerSeries p h →+* S.PS where
  toFun := torsionCosetPullbackPadicInt O Y q ze
  map_one' := pullZ_one O Y hq
  map_mul' := pullZ_mul O Y hq hze
  map_zero' := by
    rw [pullZ_eq, map_zero, torsionCosetPullback_zero O Y hq]
  map_add' f f' := by
    obtain ⟨r, hr0, hr1, hz⟩ := exists_radius_norm_rootOfUnity_sub_one_le hze
    rw [pullZ_eq, pullZ_eq, pullZ_eq, map_add,
      torsionCosetPullback_add hq hr0 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f hr0.le hr1)
        (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f' hr0.le hr1)]

theorem translatePullbackIntegralHom_fun (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    torsionCosetPullbackPadicInt O Y q ze = ⇑(translatePullbackIntegralHom O Y hq hze) := rfl

theorem pullZ_act {actA : OpenInertiaAction p (h)}
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖actA σ a i‖ ≤ 1)
    (hq : preservesLattice q) (hqe : ∀ ρ a, q (actA ρ a) = act' ρ (q a))
    (hze : ∀ i, ze i ^ (p ^ m) = 1) (σ : G) (hσ : O.res σ ∈ inertiaCongruenceLevelSet p actA m) (f : padicIntMvPowerSeries p h) :
    torsionCosetPullbackPadicInt O Y q ze (openActionSubst p actA (O.res σ) f) = Y.act σ (torsionCosetPullbackPadicInt O Y q ze f) := by
  obtain ⟨r, hr0, hr1, hz⟩ := exists_radius_norm_rootOfUnity_sub_one_le hze
  rw [pullZ_eq, pullZ_eq,
    torsionCosetPullback_equivariant O Y hA hq hqe hze σ hσ hr0 hr1 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f hr0.le hr1),
    semilinearSeriesAction_map_iota]

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
