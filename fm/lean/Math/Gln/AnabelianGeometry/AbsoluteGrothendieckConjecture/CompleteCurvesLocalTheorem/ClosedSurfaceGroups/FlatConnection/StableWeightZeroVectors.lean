import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.GaugeRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m q n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}

attribute [local irreducible] evZ

def IsThetaEigenOneAtTorsion (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)) : Prop :=
  ∀ i, ∃ la ∈ polydiscFunctionSubring p _, (∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ la = 1) ∧
    ∀ r, senDerivation₂ p d e c t (iA p (W i r)) + T.mulVec (fun r => iA p (W i r)) r = la * iA p (W i r)

theorem isThetaEigenOneAtTorsion_of_twisted (hS : TorsionTranslationRingHom p) (hJ : ClosedSurfaceClasses.UnconditionalSenOperator.SenOperatorOnJetEigenvectors p) (hp : 3 ≤ p) {U Q}
    (hB : ClosedSurfaceClasses.IsFreeSenModuleWith p d e R act c up U T Q) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)} {a} (hW : TwV p act c U H W a)
    (hL : isLogHodgeTateDecomposition p d e c up t u) : IsThetaEigenOneAtTorsion c t T W := by
  intro i
  have hB0 : ClosedSurfaceClasses.IsFreeSenModule p d e R act c up U T := by
    obtain ⟨h1, H0, H1, n1, c1, ⟨g1, g2, g3, g4, -⟩, h2⟩ := hB
    exact ⟨h1, H0, H1, n1, c1, ⟨g1, g2, g3, g4, trivial⟩, h2⟩
  obtain ⟨y, hy⟩ := hW
  obtain ⟨a0, h3⟩ := hJ hp d e act c up hB.1 H (y i) (a i) hH (fun σ hσ => (hy i σ hσ).2) t u hL
  have hY : ∀ k, invMatrixLogCoordinate c up k ∈ polydiscFunctionSubring p _ ∧ ∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ (invMatrixLogCoordinate c up k) = 0 := fun k => by
    have := fun i => mul_mem (C_mem_polydiscFunctionSubring (linearFormMatrixInv c up k i)) (show _ ∈ polydiscFunctionSubring p _ from (hS _).2.2.1 i)
    refine ⟨sum_mem fun i _ => this i, fun ζ hζ => ?_⟩
    rw [invMatrixLogCoordinate, evZ_sum hS hζ _ this]
    exact Finset.sum_eq_zero fun i _ => by
      rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) ((hS _).2.2.1 i), evZ_log hS hζ, mul_zero]
  have ht := fun j => th_eq_logCoordinate_castAdd₂ hB.1 hL j ▸ hY (Fin.castAdd e j)
  have hu := fun j => u_eq_logCoordinate_natAdd₂ hB.1 hL j ▸ hY (Fin.natAdd (d + 1) j)
  have m1 := fun j => mul_mem (C_mem_polydiscFunctionSubring (a i j)) (ht j).1
  have m2 := fun j => mul_mem (C_mem_polydiscFunctionSubring (a0 j)) (hu j).1
  have s1 := sum_mem (t := Finset.univ) fun j _ => m1 j
  have s2 := sum_mem (t := Finset.univ) fun j _ => m2 j
  refine ⟨C ((1 : ℤ) : ℂ_[p]) + ∑ j, C (a i j) * t j + ∑ l, C (a0 l) * u l,
    add_mem (add_mem (C_mem_polydiscFunctionSubring _) s1) s2, fun ζ hζ => ?_, fun r => ?_⟩
  · rw [evZ_add hS hζ (add_mem (C_mem_polydiscFunctionSubring _) s1) s2, evZ_add hS hζ (C_mem_polydiscFunctionSubring _) s1, evZ_C₂ hS hζ,
      evZ_sum hS hζ _ m1, evZ_sum hS hζ _ m2, Finset.sum_eq_zero, Finset.sum_eq_zero]
    · simp
    · exact fun j _ => by rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) (hu j).1, (hu j).2 ζ hζ, mul_zero]
    · exact fun j _ => by rw [evZ_mul hS hζ (C_mem_polydiscFunctionSubring _) (ht j).1, (ht j).2 ζ hζ, mul_zero]
  · refine MvPowerSeries.ext fun I => h3 R U T hB0 H (fun r => iA p (W i r)) 1 (multiIndexTotalDegree I) hH
      (fun σ hσ r J _ => ?_) r I le_rfl
    have h5 : semilinearVectorAction₂ p act U σ (fun r => iA p (W i r)) r = padicIntSeriesInclusion p _ (auxiliaryActionDatum p act U σ (W i) r) := by
      simp only [semilinearVectorAction₂, actA_eq_inertiaActionPowerSeriesHom, polydiscAction_iA]
      symm
      exact (map_sum (padicIntSeriesInclusion p _) _ _).trans (Finset.sum_congr rfl fun k _ => map_mul (padicIntSeriesInclusion p _) _ _)
    rw [h5, (hy i σ hσ).1, Pi.smul_apply, smul_eq_mul, mul_assoc, map_mul, MvPowerSeries.map_C,
      MvPowerSeries.coeff_C_mul, map_mul, zpow_one]
    rfl

theorem map_evZ_mul_twisted_values_eq (hS : TorsionTranslationRingHom p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _) {W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)} (hW : IsThetaEigenOneAtTorsion c t T W)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) : T.map (evZ p ζ) *
      ((Matrix.of W).transpose.map (padicIntSeriesInclusion p _)).map (evZ p ζ) = ((Matrix.of W).transpose.map (padicIntSeriesInclusion p _)).map (evZ p ζ) := by
  have hιH : ∀ f, padicIntSeriesInclusion p (d + 1 + e) f ∈ polydiscFunctionSubring p _ := fun f => (hS _).1 f
  choose la hla hla1 hla2 using hW
  rw [← matrix_map_evZ_mul hS hζ hT (B := (Matrix.of W).transpose.map (padicIntSeriesInclusion p _)) fun _ _ => hιH _]
  refine Matrix.ext fun r i => ?_
  have h1 := E_mem_polydiscFunctionSubring_and_evZ_eq_zero hS hHT hL hζ (hιH (W i r))
  have h2 := evZ_add hS hζ h1.1 (matrix_mul_apply_mem hT (N := (Matrix.of W).transpose.map (padicIntSeriesInclusion p _)) (fun _ _ => hιH _) r i)
  have h4 := evZ_mul hS hζ (hla i) (hιH (W i r))
  rw [h1.2, zero_add] at h2
  rw [hla1 i ζ hζ, one_mul] at h4
  exact h2.symm.trans ((congrArg (evZ p ζ) (hla2 i r)).trans h4)

def weightZeroKernelSubmodule (hS : TorsionTranslationRingHom p) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) (W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)) :
    Submodule (padicIntMvPowerSeries p (d + 1 + e)) (Fin R → padicIntMvPowerSeries p (d + 1 + e)) where
  carrier := {v | dZ p δ v = 0 ∧ IsWeightZeroModTwistedValues p T W v}
  add_mem' := fun {a b} ha hb => ⟨by
    have := congrArg₂ (· + ·) ha.1 hb.1
    simpa only [dZ, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this, fun ζ hζ => by
    have e : (fun r => evZ p ζ (iA p ((a + b) r))) = (fun r => evZ p ζ (iA p (a r))) + fun r => evZ p ζ (iA p (b r)) :=
      funext fun r => by
        rw [Pi.add_apply, Pi.add_apply, ← evZ_add hS hζ ((hS _).1 _) ((hS _).1 _), iA, map_add]; rfl
    rw [e, Matrix.mulVec_add]
    exact add_mem (ha.2 ζ hζ) (hb.2 ζ hζ)⟩
  zero_mem' := ⟨by simp [dZ], fun ζ hζ => by
    have e : (fun r => evZ p ζ (iA p ((0 : Fin R → padicIntMvPowerSeries p (d + 1 + e)) r))) = 0 :=
      funext fun r => by rw [Pi.zero_apply, iA, map_zero, evZ_zero hS hζ]; rfl
    rw [e, Matrix.mulVec_zero]
    exact zero_mem _⟩
  smul_mem' := fun a b hb => ⟨by
    have := congrArg (a * ·) hb.1
    simpa only [dZ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_zero] using this, fun ζ hζ => by
    have e : (fun r => evZ p ζ (iA p ((a • b) r))) = evZ p ζ (iA p a) • fun r => evZ p ζ (iA p (b r)) :=
      funext fun r => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← evZ_mul hS hζ ((hS _).1 _) ((hS _).1 _),
          iA, map_mul]; rfl
    rw [e, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (hb.2 ζ hζ)⟩

theorem weight_zero_mod_twisted_stable (hS : TorsionTranslationRingHom p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _) {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))} (σ : padicInertiaSubgroup p)
    (hU : cocycleOverPadicComplex p U σ * T.map (semilinearSeriesAction₂ p act σ) = (cocycleOverPadicComplex p U σ).map (senDerivation₂ p d e c t) + T * cocycleOverPadicComplex p U σ)
    {W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)} (hW : ∀ i, ∃ f : padicIntMvPowerSeries p (d + 1 + e), auxiliaryActionDatum p act U σ (W i) = f • W i)
    {v : Fin R → padicIntMvPowerSeries p (d + 1 + e)} (hv : IsWeightZeroModTwistedValues p T W v) : IsWeightZeroModTwistedValues p T W (auxiliaryActionDatum p act U σ v) := by
  intro ζ hζ
  obtain ⟨ζ0, h0, h1⟩ := ev_s_ex (act := act) hS hζ σ
  have hUH : ∀ i j, cocycleOverPadicComplex p U σ i j ∈ polydiscFunctionSubring p _ := fun i j => (hS _).1 _
  have e1 : ∀ v : Fin R → padicIntMvPowerSeries p (d + 1 + e), (fun r => evZ p ζ (iA p (auxiliaryActionDatum p act U σ v r))) =
      fib p U ζ σ fun r => evZ p ζ0 (iA p (v r)) := by
    intro v
    funext r
    have : iA p (auxiliaryActionDatum p act U σ v r) = ∑ k, cocycleOverPadicComplex p U σ r k * inertiaActionPowerSeriesHom act σ (iA p (v k)) := by
      simp only [polydiscAction_iA]
      exact (map_sum (padicIntSeriesInclusion p _) _ _).trans (Finset.sum_congr rfl fun k _ => map_mul (padicIntSeriesInclusion p _) _ _)
    rw [this, evZ_sum hS hζ _ fun k => mul_mem (hUH r k) (inertiaAction_mem_polydiscFunctionSubring hS σ ((hS _).1 _))]
    exact Finset.sum_congr rfl fun k _ => by
      rw [evZ_mul hS hζ (hUH r k) (inertiaAction_mem_polydiscFunctionSubring hS σ ((hS _).1 _)), h1 _ ((hS _).1 _)]; rfl
  have hsT : ∀ i j, T.map (semilinearSeriesAction₂ p act σ) i j ∈ polydiscFunctionSubring p _ := fun i j => by
    rw [Matrix.map_apply, actA_eq_inertiaActionPowerSeriesHom]; exact inertiaAction_mem_polydiscFunctionSubring hS σ (hT i j)
  have e2 : T.map (evZ p ζ) * (cocycleOverPadicComplex p U σ).map (evZ p ζ) =
      (cocycleOverPadicComplex p U σ).map (evZ p ζ) * (T.map (evZ p ζ0)).map fun a => σ • a := by
    have e3 : (T.map (evZ p ζ0)).map (fun a => σ • a) = (T.map (semilinearSeriesAction₂ p act σ)).map (evZ p ζ) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply]
      rw [actA_eq_inertiaActionPowerSeriesHom, h1 _ (hT i j)]
    rw [e3, ← matrix_map_evZ_mul hS hζ hT hUH, ← matrix_map_evZ_mul hS hζ hUH hsT, hU]
    refine Matrix.ext fun i j => ?_
    have := E_mem_polydiscFunctionSubring_and_evZ_eq_zero hS hHT hL hζ (hUH i j)
    exact ((evZ_add hS hζ this.1 (matrix_mul_apply_mem hT hUH i j)).trans (by rw [this.2, zero_add]; rfl)).symm
  have e4 : ∀ x, (T.map (evZ p ζ)).mulVec (fib p U ζ σ x) = fib p U ζ σ ((T.map (evZ p ζ0)).mulVec x) := fun x => by
    show (T.map (evZ p ζ)).mulVec (((cocycleOverPadicComplex p U σ).map (evZ p ζ)).mulVec _) = _
    rw [Matrix.mulVec_mulVec, e2, ← Matrix.mulVec_mulVec, ← inertia_smul_mulVec₃]
    rfl
  rw [e1, e4]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hv ζ0 h0)
  rw [← hx, fibreAction_sum_smul]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨f, hf⟩ := hW i
  have e : (fun r => evZ p ζ (iA p ((f • W i) r))) = evZ p ζ (iA p f) • fun r => evZ p ζ (iA p (W i r)) :=
    funext fun r => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← evZ_mul hS hζ ((hS _).1 _) ((hS _).1 _),
        iA, map_mul]; rfl
  rw [← e1, hf, e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_matrix_eq_sum_smul_add_sum_smul (hD : TransportRankOne.PowerSeriesDivisionStep p) (hp : 3 ≤ p) (hL : isLogHodgeTateDecomposition p d e c up t u)
    {F : Matrix (Fin n) (Fin m) (padicComplexPowerSeries p (d + 1 + e))} (hf : ∀ i j, HasGrowthOrderLeOne p (F i j))
    (h0 : ∀ ζ, IsPrimePowerTorsionPoint p ζ → F.map (evZ p ζ) = 0) :
    ∃ (a : Fin (d + 1) → Matrix (Fin n) (Fin m) _) (a' : Fin e → Matrix (Fin n) (Fin m) _),
      (∀ k i j, a k i j ∈ boundedFunctionSubring₂ hD hp _) ∧ (∀ k i j, a' k i j ∈ boundedFunctionSubring₂ hD hp _) ∧ F = ∑ j, t j • a j + ∑ l, u l • a' l := by
  choose a a' ha ha' h using fun i j => exists_eq_sum_coordinates_mul_bounded hD hp hL (hf i j) fun ζ hζ => congrFun (congrFun (h0 ζ hζ) i) j
  refine ⟨fun k i j => a i j k, fun k i j => a' i j k, fun k i j => ha i j k, fun k i j => ha' i j k,
    Matrix.ext fun i j => ?_⟩
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  exact h i j

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
