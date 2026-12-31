import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.DifferentiableUnit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.PureWeightSpan

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_sum formalSeriesExp)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.L0 (form chi dZ)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
open AbsoluteGrothendieck.W71.Sn (senJet_ex_const vectorAction_smul)

theorem sc_iota : (rankOneBaseCp p).ι = GaussFieldAbelConverse.zc p := RingHom.ext GaussFieldAbelConverse.Ch.rankOneBaseCp_iota

theorem sc_D0 (hp3 : 3 ≤ p) {c d : ℂ_[p]} (hd : hasCyclotomicDeriv (fun σ : padicInertiaSubgroup p => σ • c) c d) : d = 0 := by
  obtain ⟨⟨K, hK, hf⟩, hl⟩ := hd
  rw [← sc_l_eq hK] at hl
  exact AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3) K c d hK hf
    (tendsto_iff_norm_sub_tendsto_zero.1 hl)

theorem prim_of_hasCyclotomicDeriv {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} {b a : Fin h → ℂ_[p]} (hL : Lat p act N)
    (hb : hasCyclotomicDeriv (sc_b act y b) b a) : Prim p act y (a - Matrix.vecMul b N) := by
  intro w c α H _ hc hH hcy
  have hN := hL.2.2.2.2 w c hc
  obtain ⟨K, hK, -, hcw⟩ := hc
  let φ : (Fin h → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun x => x ⬝ᵥ c, map_add' := fun x x' => add_dotProduct x x' c,
      map_smul' := fun t x => smul_dotProduct t x c }
  have hφ : Continuous φ := by
    show Continuous fun x : Fin h → ℂ_[p] => ∑ j, x j * c j
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const
  have h1 := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_cyclotomic_zpow (p := p) (-w)) (hasCyclotomicDeriv_add (hasCyclotomicDeriv_map φ hφ hb) (hasCyclotomicDeriv_const (p := p) α))
  rw [one_smul, one_smul, add_zero] at h1
  have h2 := sc_D0 hL.1 (hasCyclotomicDeriv_congr (K := H ⊓ K) (hH.inter hK) (fun σ hσ => ?_) h1)
  · have h3 : (a - Matrix.vecMul b N) ⬝ᵥ c = a ⬝ᵥ c - (w : ℂ_[p]) * b ⬝ᵥ c := by
      rw [sub_dotProduct, ← Matrix.dotProduct_mulVec, hN, dotProduct_smul, smul_eq_mul]
    change ((-w : ℤ) : ℂ_[p]) * (b ⬝ᵥ c + α) + a ⬝ᵥ c = 0 at h2
    push_cast at h2
    change (a - Matrix.vecMul b N) ⬝ᵥ c = _
    linear_combination h3 + h2
  · let τ := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)
    have hχ : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ≠ 0 := by
      have := AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_ne (p := p) σ 1
      rwa [AbsoluteGrothendieck.FreeProPHodgeTateWeights.chiPow_eq, zpow_one] at this
    have e1 : (fun i => (rankOneBaseCp p).ι (y σ i)) ⬝ᵥ c = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w * τ α - α := by
      rw [sc_iota]
      exact (hcy σ hσ.1).trans (by rw [← sc_iota]; rfl)
    have e2 : (latticeMapMatrix (openActionMatrixEntry p act σ)).mulVec c = fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w * τ (c i) :=
      funext fun i => wt_vec (hcw σ hσ.2) i
    change (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (-w) * (((fun i => (rankOneBaseCp p).ι (y σ i)) +
      Matrix.vecMul (fun i => τ (b i)) (latticeMapMatrix (openActionMatrixEntry p act σ))) ⬝ᵥ c + α) = τ (b ⬝ᵥ c + α)
    rw [add_dotProduct, ← Matrix.dotProduct_mulVec, e1, e2, zpow_neg, inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero w hχ)]
    simp only [dotProduct, map_add, map_sum, map_mul, mul_add, Finset.mul_sum, mul_left_comm]
    ring

theorem sc_core {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} {b a : Fin h → ℂ_[p]} (hS : Sen p act N U T)
    (hb : hasCyclotomicDeriv (sc_b act y b) b a) {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    {v w : Fin R → padicComplexPowerSeries p h} {g : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h} (hg : hasCyclotomicDeriv g v w)
    (hv : ∀ σ ∈ K, semilinearVectorAction₂ p act U σ v = zA p (th p (y σ)) • g σ) :
    SenOperatorOnVectors p N T v = w + lg p (a - Matrix.vecMul b N) • v := by
  have h1 := sc_diff hS (hasCyclotomicDeriv_congr hK (fun σ hσ => by
    rw [vectorAction_smul, hv σ hσ, smul_smul, mul_comm (semilinearSeriesAction₂ p act σ _), sc_iota]) (hasCyclotomicDeriv_smul (hasCyclotomicDeriv_twisted_exp_logForm hb) hg))
  have hF : formalSeriesExp (lg p b) ≠ 0 := fun h0 => by
    have := senJet_ex_const (constantCoeff_logForm (p := p) b)
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have e : lg p (a - Matrix.vecMul b N) = lg p a - lg p (Matrix.vecMul b N) := map_sub (logFormLinear p h) _ _
  funext r
  have h2 := congrFun h1 r
  simp only [SenOperatorOnVectors, Matrix.mulVec_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, eulerDerivation_mul,
    senDerivation_exp (constantCoeff_logForm b), senDerivation_logForm] at h2
  simp only [SenOperatorOnVectors, e, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  apply mul_left_cancel₀ hF
  linear_combination h2

theorem act_baseChange_vector (W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (x : Fin R → padicIntMvPowerSeries p h) :
    semilinearVectorAction₂ p act W σ (fun r => zA p (x r)) = fun r => zA p (auxiliaryActionDatum p act W σ x r) := by
  funext r
  simp only [semilinearVectorAction₂, cocycleOverPadicComplex, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, zA, ← sc_iota,
    semilinearSeriesAction_map_iota]

theorem senOperator_twisted_vector {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} {b a : Fin h → ℂ_[p]} (hS : Sen p act N U T)
    (hb : hasCyclotomicDeriv (sc_b act y b) b a) {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    (m : Fin R → padicIntMvPowerSeries p h) (hm : ∀ σ ∈ K, auxiliaryActionDatum p act U σ m = (C (inertiaCyclotomicCharVal p σ) * th p (y σ)) • m) :
    SenOperatorOnVectors p N T (fun r => zA p (m r)) = (1 + lg p (a - Matrix.vecMul b N)) • fun r => zA p (m r) := by
  have h1 := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_cyclotomic_zpow (p := p) 1) (hasCyclotomicDeriv_const (p := p) fun r => zA p (m r))
  rw [one_smul, smul_zero, add_zero, Int.cast_one, one_smul] at h1
  rw [sc_core hS hb hK h1 fun σ hσ => ?_, add_smul, one_smul]
  rw [act_baseChange_vector, hm σ hσ, zpow_one, sc_iota]
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, zA, map_C, smul_eq_C_mul]
  ring

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
