import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.TateTwistCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_series_of_tateTwist_cocycle_atEveryPrime (hp3 : 2 ≤ p) (h1c : AbsoluteGrothendieck.GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p 1) (hν : AbsoluteGrothendieck.DeterminantFactorization.IsAugmentationAddCocycle p H (AbsoluteGrothendieck.DeterminantFactorization.tw p 1) ν) :
    ∃ a : MvPowerSeries (Fin 1) ℂ_[p], constantCoeff a = 0 ∧
      ∀ σ ∈ H, X 0 * pderiv (R := ℂ_[p]) 0 (substExpSubOne₂ (ν σ)) = oneVarGaloisTwist σ a - a := by
  have hE := hasSubst_of_constantCoeff_zero (a := fun _ : Fin 1 =>
    mvPowerSeriesExp (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - 1) fun _ => constantCoeff_exp_X_sub_one
  have hsig : ∀ (σ : padicInertiaSubgroup p) (g : MvPowerSeries (Fin 1) ℂ_[p]) (I : Fin 1 →₀ ℕ), coeff I (oneVarGaloisTwist σ g) =
      GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p σ ^ (I 0 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * σ • coeff I g := fun σ g I => by
    rw [oneVarGaloisTwist, coeff_rescale, coeff_map, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_one,
      zpow_natCast, Units.val_pow_eq_pow_val, map_pow, GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
    rfl
  have key : ∀ I : Fin 1 →₀ ℕ, ∃ y : ℂ_[p], (I = 0 → y = 0) ∧ ∀ σ ∈ H, (I 0 : ℂ_[p]) * coeff I (substExpSubOne₂ (ν σ)) =
      GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p σ ^ (I 0 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * σ • y - y := fun I => by
    by_cases h0 : I 0 = 0
    · exact ⟨0, fun _ => rfl, fun σ _ => by
        rw [h0, show σ • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)]; simp⟩
    obtain ⟨y, hy⟩ := h1c p H (I 0) (fun σ => (I 0 : ℂ_[p]) * coeff I (substExpSubOne₂ (ν σ))) hp3 hH (by exact_mod_cast h0)
      (continuousOn_const.mul (continuousOn_coeff_substExpSubOne hν.1 I)) fun σ hσ τ hτ => by
        have h1 : substExpSubOne₂ (ν (σ * τ)) = substExpSubOne₂ (ν σ) + oneVarGaloisTwist σ (substExpSubOne₂ (ν τ)) := by
          rw [hν.2.2 σ hσ τ hτ, ← hat_tw, substExpSubOne₂, map_add, subst_add hE]; rfl
        have h2 : σ • ((I 0 : ℂ_[p]) * coeff I (substExpSubOne₂ (ν τ))) = (I 0 : ℂ_[p]) * σ • coeff I (substExpSubOne₂ (ν τ)) := by
          change MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ _ = _
          rw [map_mul, map_natCast]; rfl
        simp only [h1, map_add, hsig, h2]
        ring
    exact ⟨y, fun h => absurd (by rw [h]; rfl) h0, hy⟩
  choose y hy0 hy using key
  obtain ⟨a, ha⟩ : ∃ a : MvPowerSeries (Fin 1) ℂ_[p], ∀ I, coeff I a = y I := ⟨y, fun _ => rfl⟩
  refine ⟨a, (ha 0).trans (hy0 0 rfl), fun σ hσ => ?_⟩
  ext I
  rw [coeff_Eul, hy I σ hσ, map_sub, hsig, ha]

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
