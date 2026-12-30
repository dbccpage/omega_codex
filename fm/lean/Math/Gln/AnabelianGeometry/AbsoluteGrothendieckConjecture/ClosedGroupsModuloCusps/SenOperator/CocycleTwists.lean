import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SenMatrix

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.Sec AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi toV dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField WtF acZ zA)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_add mvSeriesVanishesToOrder_sub formalSeriesExp
  vectorAction_smul formalSeriesExp_mul_formalSeriesExp_neg)
open scoped MvPowerSeries.WithPiTopology

theorem senOperator_sub_deriv_vanishes_on_jets {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
    (hS : Sen p act N U T) (k : ℕ) {v w : Fin R → padicComplexPowerSeries p h} {a : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h}
    (hd : hasCyclotomicDeriv a v w) {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    (ha : ∀ σ ∈ K, ∀ r, mvSeriesVanishesToOrder k (a σ r - semilinearVectorAction₂ p act U σ v r)) (r : Fin R) : mvSeriesVanishesToOrder k (SenOperatorOnVectors p N T v r - w r) := by
  obtain ⟨hv', hZ⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 v
  obtain ⟨hw', hW⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 w
  generalize jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k v) = v' at hv' hZ
  generalize jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k w) = w' at hw' hW
  let J : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) :=
    LinearMap.pi fun rK => (coeff rK.2.1).comp (LinearMap.proj rK.1)
  have hJc : Continuous J := continuous_pi fun rK =>
    (WithPiTopology.continuous_coeff ℂ_[p] rK.2.1).comp (continuous_apply rK.1)
  have hJ : ∀ (x : Fin R → padicComplexPowerSeries p h) (x' : convergentVectors p h R (torsionPointRadius p 0)), (∀ r, mvSeriesVanishesToOrder k (x r - x'.1 r)) →
      J x = jetLinearMap R sc_z0 k x' := fun x x' hx => funext fun ⟨r, K, hK⟩ => by
    show coeff K (x r) = taylorCoeffAt 0 (x'.1 r) K
    rw [taylorCoeffAt_zero_eq_coeff]
    exact Z_coeff_eq k (hx r) (mem_multiIndicesDegreeLe_iff.1 hK)
  have h1 := hasCyclotomicDeriv_map J hJc hd
  rw [hJ v ⟨v', hv'⟩ hZ, hJ w ⟨w', hw'⟩ hW] at h1
  have h2 := sc_jet_diff hS 0 (jetLinearMap R sc_z0 k) (jetL_bd sc_z0 k) (sc_jet_act k) ⟨v', hv'⟩ ⟨w', hw'⟩
    (hasCyclotomicDeriv_congr hK (fun σ hσ => hJ _ _ fun l => by
      show mvSeriesVanishesToOrder k (a σ l - semilinearVectorAction₂ p act U σ v' l)
      have h5 : mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ v l - semilinearVectorAction₂ p act U σ v' l) := by
        rw [← Pi.sub_apply, actV_sub]
        exact Z_actV k act U σ _ (fun r => hZ r) l
      simpa only [sub_add_sub_cancel] using mvSeriesVanishesToOrder_add k _ _ (ha σ hσ l) h5) h1)
  have h3 : mvSeriesVanishesToOrder k (SenOperatorOnVectors p N T v' r - w' r) := (sc_jet_eq k _ _).1 h2 r
  have h4 : mvSeriesVanishesToOrder k (SenOperatorOnVectors p N T v r - SenOperatorOnVectors p N T v' r) := by
    rw [← Pi.sub_apply, ← senOperatorOnVectors_sub]
    exact senOperator_preserves_vanishing_order k _ (fun r => hZ r) r
  have h6 := mvSeriesVanishesToOrder_sub k _ _ (mvSeriesVanishesToOrder_add k _ _ h4 h3) (hW r)
  convert h6 using 1
  ring

variable {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
  {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} {N : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]}

theorem coc_inf_of_coboundary_coordinates (hHT : openActionHodgeTateData p d e act c up) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]} {a : Fin (d + 1) → ℂ_[p]}
    (hy : ∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) :
    Coc p act (H ⊓ act.G) y := by
  let f : (Fin (d + 1 + e) → ℤ_[p]) → Fin (d + 1) → ℂ_[p] := fun x j => c j (toV p x)
  have hfc : Continuous f := continuous_pi fun j => (hHT.2.2.1 j).comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have hfi : Function.Injective f := fun x x' hx => by
    have h1 := hHT.2.2.2.2.1 (toV p x - toV p x') fun j => by
      rw [map_sub, sub_eq_zero]
      exact congrFun hx j
    exact funext fun i => Subtype.ext (congrFun (sub_eq_zero.1 h1) i)
  refine ⟨hH.inter act.G_open, inf_le_right, ?_, fun σ hσ τ hτ => hfi (funext fun j => ?_)⟩
  · rw [(hfc.isClosedEmbedding hfi).isInducing.continuousOn_iff]
    refine ContinuousOn.congr (f := fun (σ : padicInertiaSubgroup p) j => chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j)
      (Continuous.continuousOn (continuous_pi fun j => ?_)) fun σ hσ => funext fun j => hy σ hσ.1 j
    exact (((show Continuous (GaussFieldAbelConverse.zc p) from (continuous_algebraMap ℚ_[p] ℂ_[p]).comp
      continuous_subtype_val).comp (padicCyclotomicChar_cont.comp continuous_subtype_val)).mul
      ((continuous_padicAbsGalois_orbit (a j)).comp continuous_subtype_val)).sub continuous_const
  · have h1 : toV p (y σ + acZ p act σ (y τ)) = toV p (y σ) + act σ (toV p (y τ)) := by
      rw [← coe_latticeAction_eq_act hHT.1]
      rfl
    have h2 : chi p ((σ * τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = chi p (σ : padicAbsGaloisGroup p) * chi p (τ : padicAbsGaloisGroup p) := by
      simp only [chi, Subgroup.coe_mul, map_mul, Units.val_mul]
    have h3 : (σ : padicAbsGaloisGroup p) • chi p (τ : padicAbsGaloisGroup p) = chi p (τ : padicAbsGaloisGroup p) := CleanQuotientHodgeTate.cl_smul_alg p σ _
    have h4 : c j (act σ (toV p (y τ))) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • c j (toV p (y τ)) :=
      hHT.2.2.2.2.2.1 σ hσ.2 j _
    show c j _ = c j _
    rw [h1, map_add, h4, hy _ (H.mul_mem hσ.1 hτ.1), hy σ hσ.1, hy τ hτ.1, h2, sc_smul_sub, sc_smul_mul, h3,
      show ((σ * τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a j = (σ : padicAbsGaloisGroup p) • (τ : padicAbsGaloisGroup p) • a j from mul_smul _ _ _]
    ring

theorem exists_deriv_cocycleTwist_log_eq_sum (hHT : openActionHodgeTateData p d e act c up) (hL : Lat p act N) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]} {a : Fin (d + 1) → ℂ_[p]}
    (hy : ∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hl : isLogHodgeTateDecomposition p d e c up t u) :
    ∃ (b a' : Fin (d + 1 + e) → ℂ_[p]) (a0 : Fin e → ℂ_[p]),
      (∀ G hG hle, hasCyclotomicDeriv (sc_b (restrictToOpenSubgroup act G hG hle) y b) b a') ∧
      lg p (a' - Matrix.vecMul b N) = ∑ j, C (a j) * t j + ∑ l, C (a0 l) * u l := by
  obtain ⟨b, a', hb⟩ := sc_exists_b hL (coc_inf_of_coboundary_coordinates hHT hH hy)
  have hP := prim_of_hasCyclotomicDeriv hL hb
  refine ⟨b, a', fun l => ∑ i, (a' - Matrix.vecMul b N) i * up l (Pi.single i 1), fun G hG hle => hasCyclotomicDeriv_congr hG (fun σ hσ => ?_) hb, ?_⟩
  · simp only [sc_b, restrictToOpenSubgroup_mat hσ]
  · generalize a' - Matrix.vecMul b N = α at hP ⊢
    have h1 : ∀ j, a j = ∑ i, α i * c j (Pi.single i 1) := fun j => by
      rw [hP 1 _ (a j) H one_ne_zero ⟨act.G, act.G_open, le_rfl, form_latticeAction_weight_one hHT j⟩ hH fun τ hτ => by
        rw [← b0_form _ (hHT.2.2.1 j), hy τ hτ, zpow_one], Int.cast_one, one_mul]
    have h3 : ∀ i, logOneAddX₂ p i = ∑ j, C (c j (Pi.single i 1)) * t j + ∑ l, C (up l (Pi.single i 1)) * u l := hl
    simp only [lg, h1, h3, map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    congr 1 <;> exact Finset.sum_comm

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
