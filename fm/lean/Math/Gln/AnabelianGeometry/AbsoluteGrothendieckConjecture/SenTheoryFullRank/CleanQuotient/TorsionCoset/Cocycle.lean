import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.LieCoordinates

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}
    (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]} {m : ℕ}

def torsionPullbackZpHom (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) : padicIntMvPowerSeries p h →+* S.PS where
  toFun := torsionPullbackZp O Y q ze
  map_one' := torsionPullbackZp_one O Y hq
  map_mul' := torsionPullbackZp_mul O Y hq hze
  map_zero' := by
    rw [torsionPullbackZp_eq_torsionPullbackCp, map_zero, torsionPullbackCp_zero O Y hq]
  map_add' f f' := by
    obtain ⟨r, hr0, hr1, hz⟩ := exists_radius_norm_rootOfUnity_sub_one_le hze
    rw [torsionPullbackZp_eq_torsionPullbackCp, torsionPullbackZp_eq_torsionPullbackCp, torsionPullbackZp_eq_torsionPullbackCp, map_add,
      torsionPullbackCp_add hq hr0 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f hr0.le hr1)
        (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f' hr0.le hr1)]

theorem torsionPullbackZpHom_fun (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    torsionPullbackZp O Y q ze = ⇑(torsionPullbackZpHom O Y hq hze) := rfl

theorem torsionPullbackZp_act {actA : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)}
    (hA : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖actA σ a i‖ ≤ 1)
    (hq : preservesLattice q) (hqe : ∀ ρ a, q (actA ρ a) = act' ρ (q a))
    (hze : ∀ i, ze i ^ (p ^ m) = 1) (σ : G) (hσ : O.res σ ∈ congruenceLevelSet p actA m) (f : padicIntMvPowerSeries p h) :
    torsionPullbackZp O Y q ze (latticeActionSubst p actA (O.res σ) f) = Y.act σ (torsionPullbackZp O Y q ze f) := by
  obtain ⟨r, hr0, hr1, hz⟩ := exists_radius_norm_rootOfUnity_sub_one_le hze
  rw [torsionPullbackZp_eq_torsionPullbackCp, torsionPullbackZp_eq_torsionPullbackCp,
    act_torsionPullbackCp O Y hA hq hqe hze σ hσ hr0 hr1 hz (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f hr0.le hr1),
    a_actA_emb]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
