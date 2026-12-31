import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TorsionPointJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.TaylorCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogBoundedDerivation

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.J
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem taylorCoeffAt_action_zero_eq_smul {h : ℕ} (act : OpenInertiaAction p h)
    {n : ℕ} (hn : 1 ≤ n) (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) (σ : padicInertiaSubgroup p)
    (hσ : σ ∈ inertiaCongruenceLevelSet p act n) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    taylorCoeffAt z (semilinearSeriesAction₂ p act σ f) 0 = σ • taylorCoeffAt z f 0 := by
  rw [taylorCoeffAt_action_eq_sum act hn z hz hr0 hr1 hzr σ hσ hf 0, a_deg_zero, a_box_zero,
    Finset.sum_singleton]
  simp

theorem taylorCoeffAt_torsion_point_eq_zero {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u)
    (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) {Hz : Subgroup (padicInertiaSubgroup p)}
    (hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p))) {n : ℕ} (hn : 1 ≤ n) {z : Fin (d + 1 + e) → ℂ_[p]}
    (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) (hHz : ∀ σ ∈ Hz, σ ∈ inertiaCongruenceLevelSet p act n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) (j : Fin (d + 1)) :
    taylorCoeffAt z (th j) 0 = 0 := by
  set t := taylorCoeffAt z (th j) 0 with ht
  have hth := (logarithmSolution_mem_tateAlgebraEqualRadius hHT hL hr0 hr1).1 j
  have heq : ∀ σ ∈ Hz ⊓ act.G, σ • t = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * t := by
    intro σ hσ
    have h1 := taylorCoeffAt_action_zero_eq_smul act hn z hz hr0 hr1 hzr σ (hHz σ hσ.1) hth
    rw [(action_logarithmSolution_eq_cyclotomic hHT hL σ hσ.2).1 j, taylorCoeffAt_C_mul] at h1
    exact h1.symm
  refine hD0 (Hz ⊓ act.G) t t (hHzo.inter act.G_open) (fun σ hσ h1 => by rw [heq σ hσ, h1, map_one, one_mul]) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hne : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 ≠ 0 :=
    sub_ne_zero.2 (AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ.2)
  rw [heq σ hσ.1, map_sub, map_one, ← sub_one_mul, inv_mul_cancel_left₀ hne, sub_self,
    norm_zero]

theorem jet_a_jet_act {h R : ℕ} (act : OpenInertiaAction p h)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) {n : ℕ} (hn : 1 ≤ n)
    (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hzr : ∀ i, ‖z i‖ ≤ r) (σ : padicInertiaSubgroup p) (hσ : σ ∈ inertiaCongruenceLevelSet p act n) (k : ℕ)
    {v : Fin R → padicComplexPowerSeries p h} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    (∀ i, semilinearVectorAction₂ p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧
      jetCoeffsAt z k (semilinearVectorAction₂ p act U σ v) =
        twistedActionJetMap (cocycleOverPadicComplex p U σ) z (translatedActionSeries p act σ z) (fun j => σ • jetCoeffsAt z k v j) := by
  classical
  have hUA : ∀ i l, cocycleOverPadicComplex p U σ i l ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i l =>
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int (U σ i l))
  have hA : ∀ l, semilinearSeriesAction₂ p act σ (v l) ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun l =>
    (semilinearSeriesAction_mem_gaussNorm_le act hr0 hr1 σ (hv l)).1
  have hexp : ∀ i, semilinearVectorAction₂ p act U σ v i =
      ∑ l, cocycleOverPadicComplex p U σ i l * semilinearSeriesAction₂ p act σ (v l) := fun i => by
    unfold semilinearVectorAction₂
    rw [Matrix.mulVec, dotProduct]
  have hmem : ∀ i, semilinearVectorAction₂ p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i => by
    rw [hexp]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hUA i l) (hA l)
  refine ⟨hmem, ?_⟩
  funext jK
  show taylorCoeffAt z (semilinearVectorAction₂ p act U σ v jK.1) jK.2.1 = _
  rw [hexp, taylorCoeffAt_sum hr0 hzr _ _ (fun l _ => Subring.mul_mem _ (hUA _ l) (hA l))]
  show _ = ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1,
    taylorCoeffAt z (cocycleOverPadicComplex p U σ jK.1 l) q.1 *
      ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree q.2), extendByZeroMultiIndex (fun j => σ • jetCoeffsAt z k v j) l I *
        coeff q.2 (∏ i, translatedActionSeries p act σ z i ^ (I i))
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [taylorCoeffAt_mul hr0 hzr (hUA _ l) (hA l)]
  refine Finset.sum_congr rfl fun q hq => ?_
  congr 1
  rw [taylorCoeffAt_action_eq_sum act hn z hz hr0 hr1 hzr σ hσ (hv l)]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIk : I ∈ multiIndicesDegreeLe h k :=
    mem_multiIndicesDegreeLe_iff.2 ((mem_multiIndicesDegreeLe_iff.1 hI).trans (mem_multiIndicesDegreeLe_iff.1 (snd_mem_multiIndicesDegreeLe_of_mem_antidiagonal jK.2.2 hq)))
  congr 1
  unfold extendByZeroMultiIndex
  rw [dif_pos hIk]
  rfl

theorem semilinearSeriesAction_map_iota {h : ℕ} (act : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    semilinearSeriesAction₂ p act σ (MvPowerSeries.map (rankOneBaseCp p).ι f) =
      MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ f) := by
  set S : Fin h → MvPowerSeries (Fin h) ℂ_[p] :=
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver (rankOneBaseCp p).ι (openActionMatrixEntry p act σ) with hSdef
  have hmapsub : ∀ f : padicIntMvPowerSeries p h, MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ f) =
      subst S (MvPowerSeries.map (rankOneBaseCp p).ι f) :=
    fun f => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_galoisSubst_eq_subst (rankOneBaseCp p).ι (openActionMatrixEntry p act) σ f
  have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver_const _ _ i
  have hS : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hSX : ∀ i, MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ (X i)) = S i := fun i => by
    rw [hmapsub, map_X, subst_X hS]
  have hc : (fun I => σ • coeff I (MvPowerSeries.map (rankOneBaseCp p).ι f) : padicComplexPowerSeries p h) =
      MvPowerSeries.map (rankOneBaseCp p).ι f := by
    ext I
    show σ • coeff I (MvPowerSeries.map (rankOneBaseCp p).ι f) = _
    rw [coeff_map, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_ι]
    exact (coeff_map _ _ _).symm
  rw [semilinearSeriesAction_eq_subst, hc, hmapsub]
  congr 1
  funext i
  exact hSX i

theorem semilinearVectorAction_map_iota {h R : ℕ} (act : OpenInertiaAction p h)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (F : Fin R → padicIntMvPowerSeries p h) :
    semilinearVectorAction₂ p act U σ (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (F i)) =
      fun i => MvPowerSeries.map (rankOneBaseCp p).ι
        (((U σ).mulVec fun i => openActionSubst p act σ (F i)) i) := by
  funext i
  unfold semilinearVectorAction₂ cocycleOverPadicComplex
  simp only [semilinearSeriesAction_map_iota]
  rw [RingHom.map_mulVec]
  rfl

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
