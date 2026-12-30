import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetCoordinates.Naturality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.JetCoordinates.QuotientDerivative

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Matrix Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

theorem jetMap_derivative_eq_jetMap_senOperator_atEveryPrime (hS : SenAtEveryPrime p act N U T) {n m m' : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, (1 + z i) ^ p ^ n = 1)
    (hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p m) (k : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m' → ℤ_[p]))
    (s : Fin R × Fin m' → Fin R → padicIntMvPowerSeries p h) (hs : ∀ q, pc p π (s q) = Pi.single q 1)
    (hf : ∀ x, jetLinearMap R hzm k (integralVectorAtRadius m x) = ∑ q, complexPadicCoordinates p π x q • jetLinearMap R hzm k (integralVectorAtRadius m (s q)))
    {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p))) (hlev : ∀ σ ∈ K, σ ∈ inertiaCongruenceLevelSet p act (n + 1))
    {B : padicInertiaSubgroup p → Matrix (Fin R × Fin m') (Fin R × Fin m') ℤ_[p]}
    (hB : ∀ σ x, pc p π (auxiliaryActionDatum p act U σ x) = B σ *ᵥ pc p π x) {Θ : Fin R × Fin m' → Fin R × Fin m' → ℂ_[p]}
    (hΘ : isSenDerivMatrix p K (repMatrixComplexPadic p B) Θ) (x : Fin R × Fin m' → ℂ_[p]) :
    jetLinearMap R hzm k (∑ q, TT p Θ x q • integralVectorAtRadius m (s q)) = jetLinearMap R hzm k (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS m (∑ q, x q • integralVectorAtRadius m (s q))) := by
  classical
  set Λ := Fintype.linearCombination ℂ_[p] fun q => integralVectorAtRadius m (s q) with hΛ
  have hΛa : ∀ y, Λ y = ∑ q, y q • integralVectorAtRadius m (s q) := fun y => Fintype.linearCombination_apply _ _ y
  set J := jetLinearMap R hzm k with hJ
  obtain ⟨W, hW⟩ : ∃ W : padicInertiaSubgroup p → Module.End ℂ_[p] (Fin R × multiIndexDegLe h k → ℂ_[p]), ∀ σ ∈ K, ∀ v,
      J (actionConvergent act U m σ v) = W σ (σ • J v) := ⟨_, fun σ hσ v => jetL_act hzm k hz (hlev σ hσ) v⟩
  have hA : ∀ σ ∈ K, ∀ y, J (actionConvergent act U m σ (Λ y)) = J (Λ (semilinearMatrixAction p (repMatrixComplexPadic p B) σ y)) := by
    intro σ hσ y
    have h1 : ∀ q, W σ (σ • J (integralVectorAtRadius m (s q))) = ∑ q', padicIntToComplexPadic p (B σ q' q) • J (integralVectorAtRadius m (s q')) := fun q => by
      have e : actionConvergent act U m σ (integralVectorAtRadius m (s q)) = integralVectorAtRadius m (auxiliaryActionDatum p act U σ (s q)) :=
        Subtype.ext (Sec.act_baseChange_vector U σ (s q))
      rw [← hW σ hσ, e, hf]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [complexPadicCoordinates, hB, hs, Matrix.mulVec_single_one]
      rfl
    rw [hW σ hσ, hΛa, hΛa, map_sum, map_sum, inertia_smul_sum_pi₂, map_sum]
    simp only [map_smul, map_sum, inertia_smul_smul_pi₂, h1, semilinearMatrixAction, tsum_fintype, Finset.smul_sum, Finset.sum_smul, smul_smul, repMatrixComplexPadic]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_comm]
  have hC0 : ∀ v : Fin R × Fin m' → ℂ_[p], tendstoZeroCofinite p v := fun v => by
    rw [tendstoZeroCofinite, Filter.cofinite_eq_bot]; exact Filter.tendsto_bot
  have hchi : ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ↔ inertiaCyclotomicChar p σ = 1 := fun σ => Units.val_eq_one
  have key : ∀ u, (∃ w, hasSenDerivAt p K (repMatrixComplexPadic p B) u w) → J (Λ (TT p Θ u)) = J (AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS m (Λ u)) := by
    rintro u ⟨w, hw⟩
    have e : w = TT p Θ u := by
      rw [hΘ.1 u w (hC0 u) hw, infiniteMatrixMulVec_eq_sum]
      rfl
    obtain ⟨-, Hv, hHv, hle, hfix, hlim⟩ := hw
    rw [← e]
    refine quotient_deriv_eq_map_senOperator_atEveryPrime hS m J (jetL_bd hzm k) hK (fun σ hσ v hv => by rw [hW σ hσ, hv, inertia_smul_zero_pi₂, map_zero])
      (Λ u) (Λ w) hHv (fun σ hσ h1 => by rw [hA σ (hle hσ), hfix σ hσ ((hchi σ).1 h1)]) ?_
    have l1 := ((J.comp Λ).continuous_of_finiteDimensional.tendsto w).comp ((tendsto_vectorSupNorm_sub_iff p _ w).1 hlim)
    simp only [ne_eq, hchi]
    refine l1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have e1 : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) = cyclotomicCharCp p σ - 1 := by
      rw [map_sub, map_one]
      rfl
    rw [hA σ (hle hσ.1), e1, ← map_sub, ← map_sub, ← map_smul, ← map_smul]
    rfl
  rw [← hΛa, ← hΛa]
  funext j
  refine sub_eq_zero.1 (linearMap_eq_zero_of_dense_span p (fun u => ∃ w, hasSenDerivAt p K (repMatrixComplexPadic p B) u w) (fun v ε hε => ?_)
    ((LinearMap.proj j).comp ((J.comp Λ).comp (TT p Θ) - J.comp ((AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.senOperatorConvergent hS m).comp Λ)))
    (fun u hu => sub_eq_zero.2 (congrFun (key u hu) j)) x)
  obtain ⟨l, a, u, hu, hlt⟩ := hΘ.2 v (hC0 v) ε hε
  exact ⟨l, a, u, fun i => (hu i).2, hlt⟩

end

end AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
