import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.DiscRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.InversionEquivariant

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

theorem m0_tw_subst (γ : CC →+* CC) (u : Fin (m + 1) → CC) {Y : Fin h → PS m CC} (hY : MvPowerSeries.HasSubst Y)
    (F : MvPowerSeries (Fin h) CC) :
    tw γ u (MvPowerSeries.subst Y F) = MvPowerSeries.subst (fun l => tw γ u (Y l)) (MvPowerSeries.map γ F) := by
  have e : ∀ g : PS m CC, tw γ u g = MvPowerSeries.subst (u • MvPowerSeries.X) (MvPowerSeries.map γ g) := fun g => by
    rw [← MvPowerSeries.rescale_eq_subst]
    ext I
    rw [coeff_seriesTwist, MvPowerSeries.coeff_rescale, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  simp only [e]
  rw [MvPowerSeries.map_subst hY,
    MvPowerSeries.subst_comp_subst_apply (hY.map γ) (MvPowerSeries.HasSubst.smul_X _)]

theorem latticeAction_single_one (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (l : Fin h) :
    acZ p act σ (Pi.single l 1) = openActionMatrixEntry p act σ l := by
  funext j
  simp [acZ, Pi.single_apply]

theorem leafRestriction_inertiaAction [CharZero CC] {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p)
    (γ : CC →+* CC) (u : Fin (m + 1) → CC) (hγ : ∀ x, γ (io x) = io ((σ : padicAbsGaloisGroup p) • x))
    (hβ : ∀ i a, β i (acZ p act σ a) = u i * γ (β i a)) (f : padicComplexPowerSeries p h) :
    onL io β (semilinearSeriesAction₂ p act σ f) = tw γ u (onL io β f) := by
  have hφ := O.variableActionSeries_hasSubst act σ
  have e1 : semilinearSeriesAction₂ p act σ f = MvPowerSeries.subst (O.variableActionSeries act σ)
      (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) f) := rfl
  have e2 : ∀ l, onL io β (O.variableActionSeries act σ l) = tw γ u ((ex fun i => β i (Pi.single l 1)) - 1) := fun l => by
    have : O.variableActionSeries act σ l = zA p (th p (openActionMatrixEntry p act σ l) - 1) := by
      rw [O.variableActionSeries, W71.Du.rankOneBaseCp_iota_eq]; rfl
    rw [this, map_sub, map_one, onL_sub, onL_one, onL_th io β lin, ← seriesTwistRingHom_apply, map_sub, map_one,
      seriesTwistRingHom_apply, twist_expSeries, ← latticeAction_single_one]
    simp only [hβ]
  rw [e1, onL, MvPowerSeries.map_subst hφ, MvPowerSeries.subst_comp_subst_apply (hφ.map io) (onL_hs β), onL,
    m0_tw_subst γ u (onL_hs β), MvPowerSeries.map_map, MvPowerSeries.map_map]
  congr 1
  · funext l; exact e2 l
  · congr 2; ext x; exact (hγ x).symm

theorem leafRestriction_inertiaSubst [CharZero CC] {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p)
    (γ : CC →+* CC) (u : Fin (m + 1) → CC) (hγ : ∀ x, γ (io x) = io ((σ : padicAbsGaloisGroup p) • x))
    (hβ : ∀ i a, β i (acZ p act σ a) = u i * γ (β i a)) (f : padicIntMvPowerSeries p h) :
    onL io β (zA p (openActionSubst p act σ f)) = tw γ u (onL io β (zA p f)) := by
  rw [← leafRestriction_inertiaAction lin act σ γ u hγ hβ, O.action_eq_powerSeriesActionRingHom, W71.Du.powerSeriesAction_map_zc]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
