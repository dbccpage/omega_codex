import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.Flatness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.GaugeRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.GeneralTorsionPointValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.Main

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

set_option maxHeartbeats 800000 in
theorem connection_flat_mod_weight_one_atEveryPrime (hS : TorsionTranslationRingHom p) (hD : TransportRankOne.PowerSeriesDivisionStepAtEveryPrime p) (hp : 2 ≤ p) {U Q0}
    (hB : ClosedSurfaceClasses.IsFreeSenModuleWith p d e R act c up U T Q0) (hL : isLogHodgeTateDecomposition p d e c up t u) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hact : ∀ σ ∈ H, σ ∈ act.G)
    (hU : ∀ σ ∈ H, cocycleOverPadicComplex p U σ * T.map (semilinearSeriesAction₂ p act σ) =
      (cocycleOverPadicComplex p U σ).map (senDerivation₂ p d e c t) + T * cocycleOverPadicComplex p U σ)
    (E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (W : Matrix (Fin R) (Fin q) (padicComplexPowerSeries p (d + 1 + e)))
    (La : Matrix (Fin m) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (La' : Matrix (Fin q) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (g : padicComplexPowerSeries p (d + 1 + e)) (Λ : Matrix (Fin q) (Fin q) (padicComplexPowerSeries p (d + 1 + e)))
    (hE : ∀ i j, E i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hW : ∀ i j, W i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hLa : ∀ i j, La i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (hLa' : ∀ i j, La' i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hg : g ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (hI : Inv2 E W La La' g)
    (h3 : ∀ σ ∈ H, g • (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ)) = E * (La * (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ))) +
      W * (La' * (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ))))
    (h4 : ∀ σ ∈ H, ∃ D : Matrix (Fin q) (Fin q) (padicComplexPowerSeries p (d + 1 + e)), (∀ i j, D i j ∈ polydiscFunctionSubring p _) ∧
      cocycleOverPadicComplex p U σ * W.map (inertiaActionPowerSeriesHom act σ) = W * D) (hΛ : W.map (senDerivation₂ p d e c t) + T * W = W * Λ)
    (dd : (Fin (d + 1 + e) → ℂ_[p]) → Fin R → ℂ_[p])
    (hJ : ∀ ζ, IsPrimePowerTorsionPoint p ζ → ∃ Hz n π w dl y, TorsionPointFibre.IsFibreCoordinates (n := n) p act U ζ (T.map (evZ p ζ)) (dd ζ)
      (LinearMap.range (W.map (evZ p ζ)).mulVecLin) Hz π w dl y)
    (hd : ∀ ζ, IsPrimePowerTorsionPoint p ζ → ∀ y, (E.map (evZ p ζ)).mulVec y ⬝ᵥ dd ζ = 0)
    (hTW : ∀ ζ, IsPrimePowerTorsionPoint p ζ → T.map (evZ p ζ) * W.map (evZ p ζ) = W.map (evZ p ζ))
    (hTE : ∀ ζ, IsPrimePowerTorsionPoint p ζ → ∀ y, ∃ z,
      (T.map (evZ p ζ)).mulVec ((E.map (evZ p ζ)).mulVec y) = (W.map (evZ p ζ)).mulVec z) :
    ∃ (Cc : Fin (d + 1) → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (Cc' : Fin e → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
      (b' : Fin e → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))), (∀ k i j, Bd p (Cc k i j)) ∧
      (∀ Θ, Θ = E.map (senDerivation₂ p d e c t) + T * E → La * Θ = ∑ j, t j • Cc j + ∑ l, u l • Cc' l ∧
        g • Θ = E * (La * Θ) + W * (La' * Θ) + ∑ l, u l • b' l) ∧
      ∀ j k, scaledCurvatureMatrix (c j) (c k) g (Cc j) (Cc k) = 0 := by
  haveI : IsDomain (padicComplexPowerSeries p (d + 1 + e)) := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (d + 1 + e)) ℂ_[p])
  obtain ⟨hg0, i1, i2, i3, i4⟩ := hI
  have hHT := hB.1
  have BH : ∀ {f}, f ∈ boundedFunctionSubring₂AtEveryPrime hD hp (d + 1 + e) → f ∈ polydiscFunctionSubring p _ := B_H_atEveryPrime hD hp
  have hs : ∀ σ {f}, f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ → inertiaActionPowerSeriesHom act σ f ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun σ _ hf => bounded_twisted_substitution _ _ hf
  have hUB : ∀ σ i j, cocycleOverPadicComplex p U σ i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun _ _ _ => Bd_iA _
  have hXB : ∀ σ i j, (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ)) i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ :=
    fun σ => matrix_mul_apply_mem (hUB σ) fun _ _ => hs σ (hE _ _)
  have hcB := fun σ => matrix_mul_apply_mem hLa (hXB σ)
  obtain ⟨Q, hQ⟩ : ∃ Q, g • (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) = Q + E * La + W * La' :=
    ⟨g • 1 - E * La - W * La', by abel⟩
  have hQB : ∀ i j, Q i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun i j => by
    rw [show Q = g • 1 - E * La - W * La' by rw [hQ]; abel]
    refine sub_mem (sub_mem (mul_mem hg ?_) (matrix_mul_apply_mem hE hLa i j)) (matrix_mul_apply_mem hW hLa' i j)
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have hQM : ∀ {n : ℕ} (M : Matrix (Fin R) (Fin n) (padicComplexPowerSeries p (d + 1 + e))),
      g • M = E * (La * M) + W * (La' * M) + Q * M := fun M => by
    have := congrArg (· * M) hQ
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc] at this
    rw [this]; abel
  have hQE : Q * E = 0 := by simpa [i1, i3] using hQM E
  have hQW : Q * W = 0 := by simpa [i2, i4] using hQM W
  have hQQ : Q * Q = g • Q := by
    have := congrArg (Q * ·) hQ
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, hQE, hQW] using this.symm
  have hQX : ∀ σ ∈ H, Q * (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ)) = 0 := fun σ hσ =>
    left_eq_add.1 ((h3 σ hσ).symm.trans (hQM _))
  have hLX : ∀ σ ∈ H, ∀ {n : ℕ} (L : Matrix (Fin n) (Fin R) (padicComplexPowerSeries p (d + 1 + e))), L * W = 0 →
      L * (cocycleOverPadicComplex p U σ * W.map (inertiaActionPowerSeriesHom act σ)) = 0 := fun σ hσ n L h => by
    obtain ⟨D, -, hD⟩ := h4 σ hσ
    rw [hD, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  obtain ⟨Cc, Cc', hC, hC', eC⟩ := exists_mul_theta_eq_sum_smul_atEveryPrime hS hD hp hB hL E W La hE hW hLa i2 hTE
  obtain ⟨b, b', hb, hb', eb⟩ := exists_mul_theta_eq_sum_smul_atEveryPrime hS hD hp hB hL E W Q hE hW hQB hQW hTE
  have hK := fun σ (hσ : σ ∈ H) {n : ℕ} (L : Matrix (Fin n) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) =>
    senDerivation_gauge_rule_key hHT hL σ (hact σ hσ) _ (hU σ hσ) E W L _ _ Λ g (h3 σ hσ) hΛ
  generalize hΘ : E.map (senDerivation₂ p d e c t) + T * E = Θ at eC eb hK
  have h1 := hQM Θ
  rw [eb, eC] at h1
  have hG := fun σ (hσ : σ ∈ H) {n : ℕ} (L : Matrix (Fin n) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) a a' hLB ha ha' h2 (hLW : L * W = 0) =>
    gauge_rule_mod_weight_one_atEveryPrime hD hp hHT hL σ (hact σ hσ) _ E Θ W L _ _ g Cc Cc' b b' a a' (hUB σ) hE hLB (hcB σ) hg hC hC' hb hb' ha ha'
      h1 h2 (hLX σ hσ L hLW) (hK σ hσ L hLW)
  have hpt := fun ζ (hζ : IsPrimePowerTorsionPoint p ζ) (h0 : evZ p ζ g ≠ 0) => general_torsionPoint_values_atEveryPrime hS hp H hH E W La g _
    (fun _ _ => BH (hE _ _)) (fun _ _ => BH (hW _ _)) (fun _ _ => BH (hLa _ _)) (BH hg)
    (fun σ _ _ => BH (hcB σ _ _)) i1 i2 (fun σ hσ => ⟨_, fun _ _ => BH (matrix_mul_apply_mem hLa' (hXB σ) _ _), h3 σ hσ⟩) hζ h0
    (hJ ζ hζ) (hd ζ hζ) (hTW ζ hζ) (hTE ζ hζ)
  have hb0 : ∀ j, b j = 0 := fun j => by
    have k1 : Q * b j = 0 := Matrix.ext fun r r' =>
      eq_zero_of_vanishes_where_evZ_ne_zero_atEveryPrime p hS hD hp hg0 hg (matrix_mul_apply_mem hQB (hb j) r r') fun ζ hζ h0 => by
        obtain ⟨H', k1, k2, k3, k4, -⟩ := hpt ζ hζ h0
        refine evZ_mul_entry_eq_zero hS hζ h0 (fun _ _ => BH (hE _ _)) (fun _ _ => BH (hW _ _)) (fun _ _ => BH (hQB _ _))
          (fun _ _ => BH (hb j _ _)) hQE hQW (k4 _ fun σ hσ y => ?_) r r'
        have k5 := hG σ (k1 hσ) Q b b' hQB hb hb' eb hQW j
        rw [hQX σ (k1 hσ), hQE, Matrix.zero_mul, Matrix.zero_mul, zero_add, add_zero, smul_zero, sub_zero] at k5
        rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul, k3 σ hσ _ fun _ _ => BH (hb j _ _)]
        exact torsionPoint_twisted_eq_mulVec_add_mulVec hS hζ h0 σ (BH hg) (BH (hs σ hg)) (k2 σ hσ _ (BH hg)) (fun _ _ => BH (hE _ _))
          (fun _ _ => BH (hW _ _)) (fun _ _ => BH (hLa _ _)) (fun _ _ => BH (hLa' _ _)) (fun _ _ => BH (hQB _ _))
          (fun _ _ => BH (matrix_mul_apply_mem (hUB σ) (fun _ _ => hs σ (hb j _ _)) _ _)) (fun _ _ => BH (hb j _ _))
          (fun _ _ => BH (hcB σ _ _)) hQ k5 y
    have k2 := eq_zero_of_sum_smul_add_sum_smul_eq_zero₂_atEveryPrime hD hp hHT hL (fun j => g • b j - Q * b j) (fun j => g • b' j - Q * b' j)
      (fun k i i' => sub_mem (mul_mem hg (hb k i i')) (matrix_mul_apply_mem hQB (hb k) i i'))
      (fun k i i' => sub_mem (mul_mem hg (hb' k i i')) (matrix_mul_apply_mem hQB (hb' k) i i')) (by
        have k3 : g • (Q * Θ) - Q * (Q * Θ) = 0 := by rw [← Matrix.mul_assoc, hQQ, Matrix.smul_mul, sub_self]
        rw [← k3, eb]
        simp only [smul_sub, Finset.sum_sub_distrib, smul_add, Matrix.mul_add, Finset.smul_sum, Matrix.mul_sum,
          Matrix.mul_smul, smul_comm g]
        abel) j
    rw [k1, sub_zero] at k2
    exact smul_right_injective _ hg0 (k2.trans (smul_zero g).symm)
  refine ⟨Cc, Cc', b', hC, fun Θ' h => ?_, fun j k => ?_⟩
  · subst h
    refine ⟨eC, ?_⟩
    rw [eC, h1]
    simp only [hb0, smul_zero, Finset.sum_const_zero, zero_add]
  have hG2 : ∀ σ ∈ H, ∀ j, g • (La * (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ)) *
      ((C (chi p (σ : padicAbsGaloisGroup p)) : padicComplexPowerSeries p (d + 1 + e)) • (Cc j).map (inertiaActionPowerSeriesHom act σ))) =
      inertiaActionPowerSeriesHom act σ g • (Cc j * (La * (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ))) +
        g • (La * (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ))).map (auxiliaryDerivationDatum p (c j)) -
        auxiliaryDerivationDatum p (c j) g • (La * (cocycleOverPadicComplex p U σ * E.map (inertiaActionPowerSeriesHom act σ)))) := fun σ hσ j => by
    have k5 := hG σ hσ La Cc Cc' hLa hC hC' eC i2 j
    rwa [hb0, Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.mul_zero, add_zero, i1, Matrix.smul_mul,
      Matrix.one_mul, ← Matrix.mul_smul] at k5
  have hOB : ∀ r r', scaledCurvatureMatrix (c j) (c k) g (Cc j) (Cc k) r r' ∈ boundedFunctionSubring₂AtEveryPrime hD hp _ := fun r r' =>
    add_mem (sub_mem (sub_mem (mul_mem hg (dth_mem_B_of_mem_atEveryPrime hD hp _ (hC j r r')))
      (mul_mem (dth_mem_B_of_mem_atEveryPrime hD hp _ hg) (hC j r r'))) (sub_mem (mul_mem hg (dth_mem_B_of_mem_atEveryPrime hD hp _ (hC k r r')))
      (mul_mem (dth_mem_B_of_mem_atEveryPrime hD hp _ hg) (hC k r r'))))
      (sub_mem (matrix_mul_apply_mem (hC k) (hC j) r r') (matrix_mul_apply_mem (hC j) (hC k) r r'))
  have hG3 := fun σ (hσ : σ ∈ H) => scaledCurvatureMatrix_gauge (c j) (c k) (inertiaActionPowerSeriesHom act σ) _ (dth_polydiscAction hHT σ (hact σ hσ) j)
    (dth_polydiscAction hHT σ (hact σ hσ) k) _ _ _ _ (hG2 σ hσ j) (hG2 σ hσ k)
  generalize scaledCurvatureMatrix (c j) (c k) g (Cc j) (Cc k) = Ω at hOB hG3
  refine Matrix.ext fun r r' => eq_zero_of_vanishes_where_evZ_ne_zero_atEveryPrime p hS hD hp hg0 hg (hOB r r') fun ζ hζ h0 => ?_
  obtain ⟨H', k1, k2, -, -, k5⟩ := hpt ζ hζ h0
  have h7 := k5 (((evZ p ζ g)⁻¹ * (evZ p ζ g)⁻¹) • Ω.map (evZ p ζ)) fun σ hσ =>
    curvature_evZ_gauge_rule hS hζ σ (inertiaActionPowerSeriesHom act σ) (fun f hf => inertiaAction_mem_polydiscFunctionSubring hS σ hf) (k2 σ hσ) (BH hg)
      (fun i k => BH (hcB σ i k)) (fun i k => BH (hOB i k)) h0 (hG3 σ (k1 hσ))
  exact (mul_eq_zero.1 (congrFun (congrFun h7 r) r')).resolve_left (mul_ne_zero (inv_ne_zero h0) (inv_ne_zero h0))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
