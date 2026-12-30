import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.ActionModuloSaturation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.GaloisAction.Continuity

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem subst_sub_mem_maximalIdeal_pow_of_dvd (act : OpenInertiaAction p h) (k : ℕ) (σ : padicInertiaSubgroup p)
    (hσ : ∀ i j : Fin h, (p : ℤ_[p]) ^ k ∣ openActionMatrixEntry p act σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)
    (f : padicIntMvPowerSeries p h) : openActionSubst p act σ f - f ∈ padicSeriesMaximalIdeal p h ^ k := by
  have hX : ∀ i, openActionSubstAlgHom p act σ (X i) = (∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act σ i j)) - 1 := fun i => by
    rw [openActionSubstAlgHom_apply]
    exact subst_X (R := ℤ_[p]) (galoisSubstSeries_hasSubst (openActionMatrixEntry p act) σ) i
  have key := AbsoluteGrothendieck.AbelRelationTateTwists.AbIn.map_sub_self_mem_maximalIdeal_pow (openActionSubstAlgHom p act σ).toRingHom k
    (fun c => by
      change openActionSubstAlgHom p act σ (C c) = C c
      rw [show (C c : padicIntMvPowerSeries p h) = algebraMap ℤ_[p] (padicIntMvPowerSeries p h) c from rfl, AlgHom.commutes])
    (fun i => by
      change openActionSubstAlgHom p act σ (X i) ∈ _
      rw [hX]
      exact mem_maximalIdeal_of_constantCoeff_eq_zero p (galoisSubstSeries_const (openActionMatrixEntry p act) σ i))
    (fun i => by
      change openActionSubstAlgHom p act σ (X i) - X i ∈ _
      have e : (1 + X i : padicIntMvPowerSeries p h) = ∏ j, onePlusXPadicPow p j ((1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) := by
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne (Ne.symm hj), binomialPower_zero])
          (fun hi => absurd (Finset.mem_univ i) hi), Matrix.one_apply_eq, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.padicBinomialPow_one]
      rw [hX, sub_sub, e, ← Ideal.Quotient.eq, map_prod, map_prod]
      exact Finset.prod_congr rfl fun j _ => Ideal.Quotient.eq.2 (binomialPower_sub_mem_pow_of_dvd_sub p j k (hσ i j))) f
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, openActionSubstAlgHom_apply] at key

theorem exists_isContinuousPadicRep_coordinates {R n j m : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hc : ∀ a : padicRationalSpace p h, Continuous fun σ : padicInertiaSubgroup p => act σ a) (hU : IsContinuousMatrixCocycle p act U)
    (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (hπ : Coord p h n j π) (H : Subgroup (padicInertiaSubgroup p)) (hH : H ≤ act.G) :
    ∃ B : padicInertiaSubgroup p → Matrix (Fin R × Fin m) (Fin R × Fin m) ℤ_[p], isContinuousPadicRep p H B ∧
      ∀ (σ : padicInertiaSubgroup p) (x : Fin R → padicIntMvPowerSeries p h), pc p π (auxiliaryActionDatum p act U σ x) = B σ *ᵥ pc p π x := by
  classical
  choose B hB using conjugationStableSpace_holds₂ p h R n j m act U π hπ
  choose s hs using FIL.fil_surj p (R := R) π hπ.1
  refine ⟨B, ⟨fun σ hσ τ hτ => ?_, fun k => ?_⟩, hB⟩
  · refine Matrix.ext_of_mulVec_single fun q => ?_
    rw [← hs (Pi.single q 1), ← Matrix.mulVec_mulVec, ← hB, ← hB, ← hB]
    congr 1
    have hm : ∀ f, openActionSubst p act (σ * τ) f = openActionSubst p act σ (openActionSubst p act τ f) := fun f =>
      galoisSubst_mul (OpenGroupFoxCalculus.openActionMatrix act) (O.of_openActionMatrixEntry_mul act hint σ τ (hH hσ) (hH hτ)) f
    unfold auxiliaryActionDatum
    rw [hU.2.1 σ (hH hσ) τ (hH hτ), ← Matrix.mulVec_mulVec]
    congr 1
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hm, ← openActionSubstAlgHom_apply p act σ, map_sum, map_mul]
  · obtain ⟨k', hk'⟩ := hπ.2.2 k
    filter_upwards [O.eventually_dvd_openActionMatrixEntry_sub_one act hint hc k', hU.2.2 k'] with σ h2 h3 hσ q q'
    set x := s (Pi.single q' 1) with hx
    have e1 : B σ q q' = pc p π (auxiliaryActionDatum p act U σ x) q := by
      rw [hB, hx, hs, Matrix.mulVec_single_one]; rfl
    have e2 : (1 : Matrix (Fin R × Fin m) (Fin R × Fin m) ℤ_[p]) q q' = pc p π x q := by
      rw [hx, hs, Matrix.one_apply, Pi.single_apply]
    have e3 : auxiliaryActionDatum p act U σ x q.1 - x q.1 =
        ∑ r, (U σ q.1 r - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) q.1 r) * openActionSubst p act σ (x r) +
          (openActionSubst p act σ (x q.1) - x q.1) := by
      simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      abel
    have h4 := hk' (auxiliaryActionDatum p act U σ x q.1 - x q.1) (by
      rw [e3]
      exact Ideal.add_mem _ (Ideal.sum_mem _ fun r _ => Ideal.mul_mem_right _ _ (h3 (hH hσ) _ _))
        (subst_sub_mem_maximalIdeal_pow_of_dvd act k' σ h2 _)) q.2
    rw [map_sub] at h4
    rw [e1, e2]
    exact h4
end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetCoordinates₂
