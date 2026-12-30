import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.MaximalIdealOpen

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {h : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]} {g : padicIntMvPowerSeries p h} {u : padicInertiaSubgroup p → padicIntMvPowerSeries p h}

theorem continuous_actionMatrix_apply (hL : OpenSubgroupModule.Lat p act N) (i j : Fin h) : Continuous fun σ => openActionMatrixEntry p act σ i j := by
  have h1 : Continuous fun σ : padicInertiaSubgroup p => act σ (Pi.single i 1) j :=
    (continuous_apply j).comp (AbsoluteGrothendieck.OpenSubgroupModule.Sen.continuous_lattice_action hL _)
  refine continuous_induced_rng.2 (h1.congr fun σ => ?_)
  exact (AbsoluteGrothendieck.SenSplittingMarkedGroup.O.coe_openActionMatrixEntry act hL.2.1 σ i j).symm

theorem actionMatrix_one₃ (hL : OpenSubgroupModule.Lat p act N) :
    (openActionMatrixEntry p act 1 : Matrix (Fin h) (Fin h) ℤ_[p]) = (1 : Matrix (Fin h) (Fin h) ℤ_[p]) := by
  refine Matrix.ext fun i j => ?_
  apply Subtype.ext
  have e := AbsoluteGrothendieck.SenSplittingMarkedGroup.O.coe_openActionMatrixEntry act hL.2.1 1 i j
  have e1 : act 1 = 1 := by
    show act.fn 1 = 1
    unfold OpenInertiaAction.fn
    rw [dif_pos act.G.one_mem]
    exact map_one act.hom
  rw [e1] at e
  refine e.trans ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply, Pi.single_apply, hij, Ne.symm hij]

theorem act_actionMatrix_of_isOpen (hL : OpenSubgroupModule.Lat p act N) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hle : H ≤ act.G) : DeterminantFactorization.Act p H (openActionMatrixEntry p act) :=
  ⟨hH, actionMatrix_one₃ hL, fun σ hσ τ hτ => AbsoluteGrothendieck.SenSplittingMarkedGroup.O.of_openActionMatrixEntry_mul act hL.2.1 σ τ (hle hσ) (hle hτ),
    fun i j => (continuous_actionMatrix_apply hL i j).continuousOn⟩

theorem substitution_eq_push_actionMatrix (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) : openActionSubst p act σ f = DeterminantFactorization.push p (openActionMatrixEntry p act σ) f := rfl

theorem substitution_action_mul (σ : padicInertiaSubgroup p) (f f' : padicIntMvPowerSeries p h) :
    openActionSubst p act σ (f * f') = openActionSubst p act σ f * openActionSubst p act σ f' := by
  obtain ⟨R, hR⟩ := ((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (openActionMatrixEntry p act σ)).1
  simp only [substitution_eq_push_actionMatrix, ← hR, map_mul]

theorem semiInvariant_multiplier_one (hL : OpenSubgroupModule.Lat p act N) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g) :
    u 1 = 1 := by
  have e := hu 1 act.G.one_mem
  have e1 : openActionSubst p act 1 g = g :=
    (congrArg (fun M : Matrix (Fin h) (Fin h) ℤ_[p] => DeterminantFactorization.push p M g) (actionMatrix_one₃ hL)).trans
      ((DeterminantFactorization.groupRingSubstitutionRules_holds p).1 h g)
  rw [e1] at e
  exact mul_right_cancel₀ hg (e.symm.trans (one_mul g).symm)

theorem semiInvariant_multiplier_mul (hL : OpenSubgroupModule.Lat p act N) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G) : u (σ * τ) = u σ * openActionSubst p act σ (u τ) := by
  have e := hu _ (act.G.mul_mem hσ hτ)
  have e1 : openActionSubst p act (σ * τ) g = openActionSubst p act σ (openActionSubst p act τ g) :=
    (congrArg (fun M : Matrix (Fin h) (Fin h) ℤ_[p] => DeterminantFactorization.push p M g)
      (AbsoluteGrothendieck.SenSplittingMarkedGroup.O.of_openActionMatrixEntry_mul act hL.2.1 σ τ hσ hτ)).trans
      (((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (openActionMatrixEntry p act σ)).2.2.1 h (openActionMatrixEntry p act τ) g).symm
  rw [e1, hu τ hτ, substitution_action_mul, hu σ hσ] at e
  apply mul_right_cancel₀ hg
  rw [← e]; ring

theorem continuousOn_semiInvariant_multiplier (hL : OpenSubgroupModule.Lat p act N) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g) :
    ContinuousOn u act.G := by
  haveI : CompactSpace (padicIntMvPowerSeries p h) := Pi.compactSpace
  have hm : Continuous fun f : padicIntMvPowerSeries p h => f * g := continuous_id.mul continuous_const
  have hE := hm.isClosedEmbedding (mul_left_injective₀ hg)
  rw [hE.isInducing.continuousOn_iff]
  have hc := ((DeterminantFactorization.substitutionJointContinuity_holds p) (padicInertiaSubgroup p) act.G h h).1 (fun σ => openActionMatrixEntry p act σ) (fun _ => g)
    (fun a b => (continuous_actionMatrix_apply hL a b).continuousOn) (fun _ => continuousOn_const)
  have hc2 : ContinuousOn (fun σ => DeterminantFactorization.push p (openActionMatrixEntry p act σ) g) act.G := continuousOn_pi.2 hc
  exact hc2.congr fun σ hσ => (hu σ hσ).symm

theorem u_coeff (hL : OpenSubgroupModule.Lat p act N) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g)
    (I : Fin h →₀ ℕ) : ContinuousOn (fun σ => MvPowerSeries.coeff I (u σ)) act.G :=
  (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] I).comp_continuousOn (continuousOn_semiInvariant_multiplier hL hg hu)

def rankOneCocycleMatrix₂ (u : padicInertiaSubgroup p → padicIntMvPowerSeries p h) (σ : padicInertiaSubgroup p) : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h) :=
  Matrix.of fun _ _ => u σ

theorem oMod_rankOneCocycleMatrix (hL : OpenSubgroupModule.Lat p act N) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g) :
    IsContinuousMatrixCocycle p act (rankOneCocycleMatrix₂ u) := by
  refine ⟨?_, fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · refine Matrix.ext fun i j => ?_
    rw [Subsingleton.elim i j]
    simp [rankOneCocycleMatrix₂, semiInvariant_multiplier_one hL hg hu]
  · refine Matrix.ext fun i j => ?_
    simp [rankOneCocycleMatrix₂, Matrix.mul_apply, semiInvariant_multiplier_mul hL hg hu hσ hτ]
  · have hc : ContinuousAt u 1 := (continuousOn_semiInvariant_multiplier hL hg hu).continuousAt (act.G_open.mem_nhds act.G.one_mem)
    have hc1 : ContinuousAt (fun σ => u σ - 1) 1 := hc.sub continuousAt_const
    have := hc1.eventually ((AbsoluteGrothendieck.W71.Du.isOpen_maximalIdeal_pow_mvPowerSeries (p := p) (h := h) k).mem_nhds (by
      simp [semiInvariant_multiplier_one hL hg hu]))
    filter_upwards [this] with σ hσ _ i j
    rw [Subsingleton.elim i j]
    simpa [rankOneCocycleMatrix₂] using hσ

end
end AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
