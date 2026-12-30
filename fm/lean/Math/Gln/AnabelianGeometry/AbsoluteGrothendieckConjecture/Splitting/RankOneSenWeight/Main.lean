import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RankOneSenWeight.Jet
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RankOneSenWeight.LogarithmRational
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrixExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Functoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.TorsionCocycles.FixedValues

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
open AbsoluteGrothendieck.OpenSubgroupModule.Sec AbsoluteGrothendieck.OpenSubgroupModule.Sen
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {h : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]} {g : padicIntMvPowerSeries p h} {u : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
  {T : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p h)}

theorem psh_one (f : padicComplexPowerSeries p h) : OpenSubgroupModule.psh p (1 : padicAbsGaloisGroup p) (1 : Matrix (Fin h) (Fin h) ℤ_[p]) f = f := by
  unfold OpenSubgroupModule.psh
  have e2 : (fun I => (1 : padicAbsGaloisGroup p) • MvPowerSeries.coeff I f : padicComplexPowerSeries p h) = f :=
    funext fun I => (one_smul _ _).trans rfl
  rw [e2]
  have e : (fun i : Fin h => zA p (th p ((1 : Matrix (Fin h) (Fin h) ℤ_[p]) i) - 1)) = MvPowerSeries.X := by
    funext i
    have e1 : (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i = Pi.single i 1 := by
      funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e1, ap_th_grp, (DeterminantFactorization.w64_GR p h).2.2.2.1]
    simp
  rw [e, MvPowerSeries.subst_self]
  rfl

theorem EA_zA_eq_senOperator_mul (hS : OpenSubgroupModule.Sen p act N (rankOneCocycleMatrix₂ u) T) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g) :
    LogarithmicVectorField p N (zA p g) = T 0 0 * zA p g := by
  have hS1 := sen_trivial_module hS.1 (h := h)
  let J : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h) := Matrix.of fun _ _ => g
  have key := (sen_functoriality p h 1 h 1 act act N N _ _ T 0 hS hS1 1 (1 : Matrix (Fin h) (Fin h) ℤ_[p]) J act.G act.G_open
    (fun τ hτ => ?_)).2
  · have := congrFun (congrFun key 0) 0
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_mul, add_zero, J, Matrix.of_apply,
      Fin.sum_univ_one] at this
    rw [← this, show OpenSubgroupModule.psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (1 : Matrix (Fin h) (Fin h) ℤ_[p]) (T 0 0) = T 0 0 from
      psh_one _]
    exact mul_comm _ _
  · have e1 : (1 : padicInertiaSubgroup p) * τ * (1 : padicInertiaSubgroup p)⁻¹ = τ := by simp
    rw [e1]
    refine ⟨fun i => ?_, ?_⟩
    · funext j
      simp [acZ, Finset.sum_apply, Pi.smul_apply, Matrix.one_apply]
    · have eP : ((rankOneCocycleMatrix₂ u τ).map (zA p)).map
          (OpenSubgroupModule.psh p ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (1 : Matrix (Fin h) (Fin h) ℤ_[p])) = (rankOneCocycleMatrix₂ u τ).map (zA p) :=
        Matrix.ext fun i l => psh_one _
      rw [eP, Matrix.one_mul, ← Matrix.map_mul]
      congr 1
      refine Matrix.ext fun i l => ?_
      simp only [Matrix.mul_apply, Matrix.map_apply, J, Matrix.of_apply, Fin.sum_univ_one, rankOneCocycleMatrix₂]
      rw [hu τ hτ, mul_comm]

theorem continuousOn_ev_multiplier (hL : OpenSubgroupModule.Lat p act N) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g)
    {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : ContinuousOn (fun σ => ev p ζ (u σ)) act.G :=
  ((DeterminantFactorization.w64_EV p h).2.2 hζ.choose ζ hζ.choose_spec).2.2.2.2.2 _ _ u (u_coeff hL hg hu)

theorem ev_tend (hL : OpenSubgroupModule.Lat p act N) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g)
    {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : Tendsto (fun σ => ev p ζ (u σ)) (𝓝 1) (𝓝 1) := by
  have := ((continuousOn_ev_multiplier hL hg hu hζ).continuousAt (act.G_open.mem_nhds act.G.one_mem)).tendsto
  rwa [semiInvariant_multiplier_one hL hg hu, AbsoluteGrothendieck.WeightTowerSplitting.Pt.pt_ev_one hζ] at this

theorem evA_senOperator_eq_weight (hS : OpenSubgroupModule.Sen p act N (rankOneCocycleMatrix₂ u) T) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g)
    {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {w : ℂ_[p]} (hw : DeterminantFactorization.HasSenWeight p (fun σ => padicLogSeries p (ev p ζ (u σ))) w) :
    evA p ζ (T 0 0) = w := by
  obtain ⟨y, hy, hd⟩ := (evA_senOperator_at_torsion_point hS hζ).2
  exact derivative_eq_senWeight hS.1.1 hy hd (ev_tend hS.1 hg hu hζ) hw

theorem exists_open_subgroup_constantCoeff_eq_one (hS : OpenSubgroupModule.Sen p act N (rankOneCocycleMatrix₂ u) T) (hg : g ≠ 0) (hu : ∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g)
    (h0 : evA p 1 (T 0 0) = 0) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      ∀ σ ∈ H, MvPowerSeries.constantCoeff (u σ) = 1 := by
  have hL := hS.1
  have hp : p ≠ 2 := by have := hL.1; omega
  have t1 : Tor p (1 : Fin h → ℂ_[p]) := ap_tor_one
  have hp0 : (0 : ℝ) < (p : ℝ) ^ (-2 : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  obtain ⟨K, oK, hK⟩ := exists_open_subgroup_of_eventually (eventually_norm_sub_one_lt_of_tendsto (ev_tend hL hg hu t1) hp0)
  have E1 := (DeterminantFactorization.w64_EV p h).1
  have hlt : ∀ σ ∈ K, ‖ev p 1 (u σ) - 1‖ < 1 := fun σ hσ => by
    have := prime_zpow_neg_two_le_quarter (p := p); have := hK σ hσ; linarith
  have hex : ∀ σ, ∃ l : ℚ_[p], σ ∈ K → algebraMap ℚ_[p] ℂ_[p] l = padicLogSeries p (ev p 1 (u σ)) := fun σ => by
    by_cases hσ : σ ∈ K
    · have h1 := hlt σ hσ
      rw [E1] at h1 ⊢
      exact (exists_padic_eq_padicLogSeries h1).imp fun l hl _ => hl
    · exact ⟨0, fun h1 => absurd h1 hσ⟩
  choose la hla using hex
  have hI : Isometry (algebraMap ℚ_[p] ℂ_[p]) := AddMonoidHomClass.isometry_of_norm _ padicComplex_norm_algebraMap
  have oH : IsOpen ((K ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := oK.inter act.G_open
  have hc : ContinuousOn la (K ⊓ act.G : Subgroup (padicInertiaSubgroup p)) := by
    rw [hI.isEmbedding.isInducing.continuousOn_iff]
    refine (AbsoluteGrothendieck.DeterminantFactorization.TorsionCocycles.to_log_cont.comp ((continuousOn_ev_multiplier hL hg hu t1).mono fun σ hσ => hσ.2)
      fun σ hσ => hlt σ hσ.1).congr fun σ hσ => hla σ hσ.1
  have ha : ∀ σ ∈ K ⊓ act.G, ∀ τ ∈ K ⊓ act.G, la (σ * τ) = la σ + la τ := fun σ hσ τ hτ => by
    apply hI.injective
    rw [map_add, hla σ hσ.1, hla τ hτ.1, hla _ (K.mul_mem hσ.1 hτ.1),
      ← LogMul_thm _ _ (hlt σ hσ.1) (hlt τ hτ.1), semiInvariant_multiplier_mul hL hg hu hσ.2 hτ.2, E1, E1, E1, map_mul,
      substitution_eq_push_actionMatrix, (((DeterminantFactorization.groupRingSubstitutionRules_holds p).2 h h (openActionMatrixEntry p act σ)).2.2.2 (u τ)).1]
    exact congrArg _ (map_mul _ _ _)
  obtain ⟨⟨w, hw, -⟩, -, hz⟩ := DeterminantFactorization.homWeightExistsUnique_holds₂ p hp _ la oH hc ha
  have e := evA_senOperator_eq_weight hS hg hu t1 ((DeterminantFactorization.senWeightRules_holds p hp).2.2.1 _ _ w K oK hla hw)
  rw [h0] at e
  subst e
  refine ⟨_, oH, inf_le_right, fun σ hσ => ?_⟩
  have e1 := hla σ hσ.1
  rw [hz hw σ hσ, map_zero] at e1
  have e2 := LogNorm_thm _ (hK σ hσ.1).le
  rw [← e1, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, E1] at e2
  have e3 : GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (u σ)) = GaussFieldAbelConverse.zc p 1 := by
    rw [map_one, ← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]; exact e2
  exact Subtype.ext (hI.injective e3)

theorem rankOne_senWeight_holds : Lnk_Cut p := by
  intro h act N g u hL hg hu
  have hp : p ≠ 2 := by have := hL.1; omega
  obtain ⟨T, hS⟩ := exists_sen_matrix p h 1 act N _ hL (oMod_rankOneCocycleMatrix hL hg hu)
  refine ⟨T 0 0, EA_zA_eq_senOperator_mul hS hu, fun r hr => hS.2.2.1 r hr 0 0, ?_, fun ζ hζ => (evA_senOperator_at_torsion_point hS hζ).1, fun h0 => ?_⟩
  · obtain ⟨n1, c', hb⟩ := hS.2.2.2.1
    exact ⟨n1, c', fun k hk => hb k hk 0 0⟩
  · obtain ⟨H, oH, lH, hH⟩ := exists_open_subgroup_constantCoeff_eq_one hS hg hu (h0 1 ap_tor_one)
    have hA := act_actionMatrix_of_isOpen hL oH lH
    have hM : DeterminantFactorization.IsOneUnitMulCocycle p H (openActionMatrixEntry p act) u :=
      ⟨fun I => (u_coeff hL hg hu I).mono lH, hH, fun σ hσ τ hτ => semiInvariant_multiplier_mul hL hg hu (lH hσ) (lH hτ)⟩
    have hex : ∀ σ, ∃ ν, σ ∈ H → DeterminantFactorization.IsIntegralLogarithm p (u σ) ν := fun σ => by
      by_cases hσ : σ ∈ H
      · exact ((DeterminantFactorization.integralLogarithmRules_holds p hp h).1 _ (hH σ hσ)).imp fun ν hν _ => hν.1
      · exact ⟨0, fun h1 => absurd h1 hσ⟩
    choose ν hν using hex
    obtain ⟨γ, hγ⟩ := (DeterminantFactorization.senWeightsExist_holds₃ p hp h H _ u ν hA hM hν).2.1
    refine ⟨H, lH, hA, hM, fun ξ hξ => ?_⟩
    have e := evA_senOperator_eq_weight hS hg hu hξ (hγ ξ hξ)
    rw [h0 ξ hξ] at e
    have := hγ ξ hξ
    rw [← e] at this
    exact this

end
end AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
