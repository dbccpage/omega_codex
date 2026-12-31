import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.DifferentiableUnit

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_sum formalSeriesExp)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.L0 (form chi dZ)
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
open AbsoluteGrothendieck.W71.Ch (koszulContraction kos_exp kos_kill)
open AbsoluteGrothendieck.W71.Sn (vectorAction_smul)
open Matrix

theorem sen_mulVec_cocycle_twist_atEveryPrime {y : padicInertiaSubgroup p → Fin h → ℤ_[p]} {b a : Fin h → ℂ_[p]} (hS : SenAtEveryPrime p act N U T)
    (hb : hasCyclotomicDeriv (sc_b act y b) b a) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (T' : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h))
    (δ : Fin R → Fin h → ℤ_[p]) (hS' : SenAtEveryPrime p act N U' T') (hδ : δ ≠ 0)
    (h1 : ∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m))
    (h2 : ∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m)
    (v : Fin R → padicComplexPowerSeries p h) (hv : ∑ r, v r * zA p (th p (δ r) - 1) = 0) :
    T'.mulVec v = T.mulVec v + lg p (a - Matrix.vecMul b N) • v := by
  classical
  let dz : Fin R → padicIntMvPowerSeries p h := fun r => th p (δ r) - 1
  let D : Fin R → padicComplexPowerSeries p h := fun r => zA p (dz r)
  set α := lg p (a - Matrix.vecMul b N) with hα
  let Z : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h) := T' - T - α • 1
  have hV : ∀ (W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) σ x,
      semilinearVectorAction₂ p act W σ x = (W σ).map (zA p) *ᵥ fun r => powerSeriesActionRingHom act σ (x r) := fun W σ x => by
    simp only [semilinearVectorAction₂, cocycleOverPadicComplex, sc_iota, action_eq_powerSeriesActionRingHom]
  have e1 : ∀ σ ∈ H, ∀ x, powerSeriesActionRingHom act σ (x ⬝ᵥ D) = semilinearVectorAction₂ p act U σ x ⬝ᵥ D := fun σ hσ x => by
    have h4 : ∀ r, powerSeriesActionRingHom act σ (D r) = ∑ l, zA p (U σ l r) * D l := fun r => by
      have h5 := congrArg (zA p) (h1 σ hσ (Pi.single r 1))
      rw [OpenGroupFoxCalculus.omv_single_eq_column, show dZ p δ (Pi.single r 1) = dz r by simp [dZ, dz, Pi.single_apply]] at h5
      rw [AbsoluteGrothendieck.W71.Du.powerSeriesAction_map_zc, ← h5, dZ, map_sum]
      exact Finset.sum_congr rfl fun l _ => map_mul _ _ _
    rw [hV]
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, h4, Finset.mul_sum, Finset.sum_mul, Matrix.map_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsum : ∀ (W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) σ
      (x : Fin R → Fin R → padicComplexPowerSeries p h), semilinearVectorAction₂ p act W σ (∑ r, x r) =
      ∑ r, semilinearVectorAction₂ p act W σ (x r) := fun W σ x => by
    simp only [hV, ← mulVec_sum]
    exact congrArg _ (funext fun r => by simp)
  have e2 : ∀ σ ∈ H, ∀ x x', semilinearVectorAction₂ p act U' σ (koszulContraction D x x') =
      zA p (th p (y σ)) • semilinearVectorAction₂ p act U σ (koszulContraction D x x') := fun σ hσ x x' => by
    rw [kos_exp]
    simp only [hsum, vectorAction_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    have h4 : koszulContraction D (Pi.single r 1) (Pi.single l 1) =
        fun q => zA p (koszulContraction dz (Pi.single r 1) (Pi.single l 1) q) :=
      funext fun q => by simp [koszulContraction, D, Pi.single_apply, apply_ite (zA p (h := h))]
    rw [h4, act_baseChange_vector, act_baseChange_vector, h2 σ hσ _ (show koszulContraction dz _ _ ⬝ᵥ dz = 0 by simp [koszulContraction, mul_comm]), smul_comm]
    exact congrArg _ (funext fun q => map_mul _ _ _)
  have e3 : ∀ σ ∈ H, ∀ x x', koszulContraction D (semilinearVectorAction₂ p act U σ x) (semilinearVectorAction₂ p act U σ x') =
      semilinearVectorAction₂ p act U σ (koszulContraction D x x') := fun σ hσ x x' => by
    rw [koszulContraction, koszulContraction, ← e1 σ hσ, ← e1 σ hσ, ← actV_sub, vectorAction_smul, vectorAction_smul, action_eq_powerSeriesActionRingHom,
      action_eq_powerSeriesActionRingHom]
  have hZv : ∀ x, Z *ᵥ x = T' *ᵥ x - (T *ᵥ x + α • x) := fun x => by
    simp only [Z, sub_mulVec, smul_mulVec, one_mulVec]
    rw [sub_sub]
  have hSS : ∀ u ∈ sc_S act N U T, ∀ u' ∈ sc_S act N U T, Z *ᵥ koszulContraction D u u' = 0 := fun u hu u' hu' => by
    obtain ⟨t, ht⟩ := exists_hasCyclotomicDeriv_koszul D hu hu'
    have h3 := hasCyclotomicDeriv_congr hH (fun σ hσ => e3 σ hσ u u') ht
    have h4 := sc_core_atEveryPrime hS' hb hH h3 fun σ hσ => e2 σ hσ u u'
    rw [← sc_diff_atEveryPrime hS h3] at h4
    rw [hZv]
    funext r
    have h5 := congrFun h4 r
    simp only [SenOperatorOnVectors, Pi.add_apply, ← hα] at h5
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    linear_combination h5
  have hZ : ∀ x x', Z *ᵥ koszulContraction D x x' = 0 := fun x x' =>
    sc_dense_atEveryPrime hS (Z.mulVecLin.comp (koszulBilinear D x)) (fun u' hu' =>
      sc_dense_atEveryPrime hS (Z.mulVecLin.comp ((koszulBilinear D).flip u')) (fun u hu => hSS u hu u' hu') x) x'
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hδ
  have hD : D r ≠ 0 := fun h0 => hr (funext fun q => by
    have h5 : zA p (th p (δ r)) = 1 := sub_eq_zero.mp (by rw [← map_one (zA p), ← map_sub]; exact h0)
    have h6 := sc_ex_lin (fun i => (rankOneBaseCp p).ι (δ r i)) q
    rw [← sc_th_ex, sc_iota, h5, coeff_one, if_neg (by simp)] at h6
    exact norm_eq_zero.mp (by rw [← GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, ← h6, norm_zero]))
  exact sub_eq_zero.1 ((hZv v).symm.trans (kos_kill (fun r l => hZ _ _) hD hv))

variable (p) in
theorem sc_sec_atEveryPrime : Sec_Cut_atEveryPrime p := by
  intro h act N H y hL hy
  obtain ⟨b, a, hb⟩ := sc_exists_b_atEveryPrime hL hy
  exact ⟨_, prim_of_hasCyclotomicDeriv_atEveryPrime hL hb, fun R U T hS => ⟨senOperator_twisted_vector_atEveryPrime hS hb hy.1, sen_mulVec_cocycle_twist_atEveryPrime hS hb hy.1⟩⟩

end

end AbsoluteGrothendieck.OpenSubgroupModule.Sec
