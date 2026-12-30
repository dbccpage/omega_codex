import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmicCoordinates

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem taylorCoeffAt_zero {g : ℕ} (z : Fin g → ℂ_[p]) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (0 : MvPowerSeries (Fin g) ℂ_[p]) I = 0 := by
  unfold taylorCoeffAt
  simp

theorem taylorCoeffAt_sum {g : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin g → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r)
    {κ : Type*} (s : Finset κ) (f : κ → MvPowerSeries (Fin g) ℂ_[p])
    (hf : ∀ l ∈ s, f l ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (∑ l ∈ s, f l) I = ∑ l ∈ s, taylorCoeffAt z (f l) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorCoeffAt_zero]
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl,
      taylorCoeffAt_add hr0 hzr (hf l (Finset.mem_insert_self l s))
        (Subring.sum_mem _ fun x hx => hf x (Finset.mem_insert_of_mem hx)) I,
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem taylorCoeffAt_mul {g : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin g → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r)
    {f f' : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) (K : Fin g →₀ ℕ) :
    taylorCoeffAt z (f * f') K = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal K,
      taylorCoeffAt z f q.1 * taylorCoeffAt z f' q.2 := by
  rw [taylorCoeffAt_mul_eq_cauchyProductCoeff hr0 hzr hf hf' K]
  rfl

theorem a_deg_zero {g : ℕ} : multiIndexTotalDegree (0 : Fin g →₀ ℕ) = 0 := by
  rw [multiIndexTotalDegree_eq_sum]
  simp

theorem a_box_zero {g : ℕ} : multiIndicesDegreeLe g 0 = {0} := by
  ext I
  rw [mem_multiIndicesDegreeLe_iff, Finset.mem_singleton]
  constructor
  · intro h
    exact eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
  · rintro rfl
    rw [a_deg_zero]

theorem taylorCoeffAt_action_zero {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    {n : ℕ} (hn : 1 ≤ n) (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) (σ : padicInertiaSubgroup p)
    (hσ : σ ∈ congruenceLevelSet p act n) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    taylorCoeffAt z (inertiaPowerSeriesAction p act σ f) 0 = σ • taylorCoeffAt z f 0 := by
  rw [taylorCoeffAt_action act hn z hz hr0 hr1 hzr σ hσ hf 0, a_deg_zero, a_box_zero,
    Finset.sum_singleton]
  simp

theorem a_th_z {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u)
    (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) {Hz : Subgroup (padicInertiaSubgroup p)}
    (hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p))) {n : ℕ} (hn : 1 ≤ n) {z : Fin (d + 1 + e) → ℂ_[p]}
    (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) (hHz : ∀ σ ∈ Hz, σ ∈ congruenceLevelSet p act n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) (j : Fin (d + 1)) :
    taylorCoeffAt z (th j) 0 = 0 := by
  set t := taylorCoeffAt z (th j) 0 with ht
  have hth := (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.logCoordinates_mem_tateAlgebra hHT hL hr0 hr1).1 j
  have heq : ∀ σ ∈ Hz, σ • t = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * t := by
    intro σ hσ
    have h1 := taylorCoeffAt_action_zero act hn z hz hr0 hr1 hzr σ (hHz σ hσ) hth
    rw [(AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_logCoordinates hHT hL σ).1 j, taylorCoeffAt_C_mul] at h1
    exact h1.symm
  refine hD0 Hz t t hHzo (fun σ hσ h1 => by rw [heq σ hσ, h1, map_one, one_mul]) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hne : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 ≠ 0 :=
    sub_ne_zero.2 (AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ.2)
  rw [heq σ hσ.1, map_sub, map_one, ← sub_one_mul, inv_mul_cancel_left₀ hne, sub_self,
    norm_zero]

def twistedActionJetMap {h R k : ℕ} (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (z : Fin h → ℂ_[p])
    (ψ : Fin h → padicComplexPowerSeries p h) :
    (Fin R × multiIndexDegLe h k → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) where
  toFun y jK := ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1,
    taylorCoeffAt z (B jK.1 l) q.1 *
      ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree q.2), extendByZeroMultiIndex y l I * coeff q.2 (∏ i, ψ i ^ (I i))
  map_add' y y' := by
    funext jK
    simp only [Pi.add_apply, extendByZeroMultiIndex_add, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a y := by
    funext jK
    simp only [Pi.smul_apply, extendByZeroMultiIndex_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun I _ => ?_
    ring

theorem a_jet_act {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) {n : ℕ} (hn : 1 ≤ n)
    (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hzr : ∀ i, ‖z i‖ ≤ r) (σ : padicInertiaSubgroup p) (hσ : σ ∈ congruenceLevelSet p act n) (k : ℕ)
    {v : Fin R → padicComplexPowerSeries p h} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    (∀ i, inertiaTwistedVectorAction p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧
      jetCoeffsAt z k (inertiaTwistedVectorAction p act U σ v) =
        twistedActionJetMap (cocycleOverPadicComplex p U σ) z (shiftedActionSeries p act σ z) (fun j => σ • jetCoeffsAt z k v j) := by
  classical
  have hUA : ∀ i l, cocycleOverPadicComplex p U σ i l ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i l =>
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int (U σ i l))
  have hA : ∀ l, inertiaPowerSeriesAction p act σ (v l) ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun l =>
    (a_actA_mem act hr0 hr1 σ (hv l)).1
  have hexp : ∀ i, inertiaTwistedVectorAction p act U σ v i =
      ∑ l, cocycleOverPadicComplex p U σ i l * inertiaPowerSeriesAction p act σ (v l) := fun i => by
    unfold inertiaTwistedVectorAction
    rw [Matrix.mulVec, dotProduct]
  have hmem : ∀ i, inertiaTwistedVectorAction p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun i => by
    rw [hexp]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hUA i l) (hA l)
  refine ⟨hmem, ?_⟩
  funext jK
  show taylorCoeffAt z (inertiaTwistedVectorAction p act U σ v jK.1) jK.2.1 = _
  rw [hexp, taylorCoeffAt_sum hr0 hzr _ _ (fun l _ => Subring.mul_mem _ (hUA _ l) (hA l))]
  show _ = ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1,
    taylorCoeffAt z (cocycleOverPadicComplex p U σ jK.1 l) q.1 *
      ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree q.2), extendByZeroMultiIndex (fun j => σ • jetCoeffsAt z k v j) l I *
        coeff q.2 (∏ i, shiftedActionSeries p act σ z i ^ (I i))
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [taylorCoeffAt_mul hr0 hzr (hUA _ l) (hA l)]
  refine Finset.sum_congr rfl fun q hq => ?_
  congr 1
  rw [taylorCoeffAt_action act hn z hz hr0 hr1 hzr σ hσ (hv l)]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hIk : I ∈ multiIndicesDegreeLe h k :=
    mem_multiIndicesDegreeLe_iff.2 ((mem_multiIndicesDegreeLe_iff.1 hI).trans (mem_multiIndicesDegreeLe_iff.1 (snd_mem_multiIndicesDegreeLe_of_mem_antidiagonal jK.2.2 hq)))
  congr 1
  unfold extendByZeroMultiIndex
  rw [dif_pos hIk]
  rfl

theorem a_actA_emb {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    inertiaPowerSeriesAction p act σ (MvPowerSeries.map (rankOneBaseCp p).ι f) =
      MvPowerSeries.map (rankOneBaseCp p).ι (latticeActionSubst p act σ f) := by
  set S : Fin h → MvPowerSeries (Fin h) ℂ_[p] :=
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ) with hSdef
  have hmapsub : ∀ f : padicIntMvPowerSeries p h, MvPowerSeries.map (rankOneBaseCp p).ι (latticeActionSubst p act σ f) =
      subst S (MvPowerSeries.map (rankOneBaseCp p).ι f) :=
    fun f => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_galoisSubst_eq_subst (rankOneBaseCp p).ι (latticeActionMatrixEntry p act) σ f
  have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver_const _ _ i
  have hS : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hSX : ∀ i, MvPowerSeries.map (rankOneBaseCp p).ι (latticeActionSubst p act σ (X i)) = S i := fun i => by
    rw [hmapsub, map_X, subst_X hS]
  have hc : (fun I => σ • coeff I (MvPowerSeries.map (rankOneBaseCp p).ι f) : padicComplexPowerSeries p h) =
      MvPowerSeries.map (rankOneBaseCp p).ι f := by
    ext I
    show σ • coeff I (MvPowerSeries.map (rankOneBaseCp p).ι f) = _
    rw [coeff_map, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.a_smul_ι]
    exact (coeff_map _ _ _).symm
  rw [a_actA_eq, hc, hmapsub]
  congr 1
  funext i
  exact hSX i

theorem a_actV_emb {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (F : Fin R → padicIntMvPowerSeries p h) :
    inertiaTwistedVectorAction p act U σ (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (F i)) =
      fun i => MvPowerSeries.map (rankOneBaseCp p).ι
        (((U σ).mulVec fun i => latticeActionSubst p act σ (F i)) i) := by
  funext i
  unfold inertiaTwistedVectorAction cocycleOverPadicComplex
  simp only [a_actA_emb]
  rw [RingHom.map_mulVec]
  rfl

theorem a_jet_emb {h R k : ℕ} (z : Fin h → ℂ_[p]) (F : Fin R → padicIntMvPowerSeries p h) :
    jetCoeffsAt z k (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (F i)) =
      fun jK => padicSeriesVecJet p k z F jK.1 jK.2.1 := by
  funext jK
  simp only [jetCoeffsAt, padicSeriesVecJet]
  rw [if_pos (mem_multiIndicesDegreeLe_iff.1 jK.2.2), taylorSeries_apply_eq_taylorCoeffAt]

theorem a_jet_lin {h R k : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin h → ℂ_[p]}
    (hzr : ∀ i, ‖z i‖ ≤ r) {N : ℕ} (a : Fin N → ℂ_[p]) (u : Fin N → Fin R → padicComplexPowerSeries p h)
    (hu : ∀ q i, u q i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    jetCoeffsAt z k (fun i => ∑ q, C (a q) * u q i) = ∑ q, a q • jetCoeffsAt z k (u q) := by
  funext jK
  simp only [jetCoeffsAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [taylorCoeffAt_sum hr0 hzr _ _ (fun q _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
    (hu q _))]
  simp only [taylorCoeffAt_C_mul]

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
