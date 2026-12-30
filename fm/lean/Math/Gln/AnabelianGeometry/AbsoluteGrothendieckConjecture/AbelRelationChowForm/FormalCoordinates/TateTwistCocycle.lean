import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.PushforwardInCoordinates

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_Eul (g : MvPowerSeries (Fin 1) ℂ_[p]) (I : Fin 1 →₀ ℕ) :
    coeff I (X 0 * pderiv (R := ℂ_[p]) 0 g) = (I 0 : ℂ_[p]) * coeff I g := by
  rcases h : I 0 with _ | n
  · obtain rfl : I = 0 := Finsupp.ext fun i => by rw [Subsingleton.elim i 0, h]; rfl
    simp
  · obtain rfl : I = Finsupp.single 0 1 + Finsupp.single 0 n := Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0, h]; simp [add_comm]
    rw [X_def, coeff_add_monomial_mul, coeff_pderiv, add_comm (Finsupp.single 0 n)]
    simp [mul_comm]

theorem hat_tw (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p 1) :
    substExpSubOne₂ (AbsoluteGrothendieck.DeterminantFactorization.push p (AbsoluteGrothendieck.DeterminantFactorization.tw p 1 σ) f) = oneVarGaloisTwist σ (substExpSubOne₂ f) := by
  have hE := hasSubst_of_constantCoeff_zero (a := fun _ : Fin 1 =>
    mvPowerSeriesExp (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - 1) fun _ => constantCoeff_exp_X_sub_one
  have h1 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (substExpSubOne₂ f) = substExpSubOne₂ f := by
    rw [substExpSubOne₂, map_subst hE]
    congr 1
    · funext i
      rw [map_sub, map_one, mvPowerSeriesExp, PowerSeries.map_subst (PowerSeries.HasSubst.X 0), PowerSeries.map_exp, map_X]
    · ext I
      rw [coeff_map, coeff_map]
      exact AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota_fix σ _
  have hs : HasSubst ((fun _ : Fin 1 => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) • X : Fin 1 → MvPowerSeries (Fin 1) ℂ_[p]) :=
    HasSubst.smul_X _
  have hc : ∀ s, constantCoeff (((fun _ : Fin 1 => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) • X :
      Fin 1 → MvPowerSeries (Fin 1) ℂ_[p]) s) = 0 := fun s => by simp [Pi.smul_apply']
  rw [oneVarGaloisTwist, h1, rescale_eq_subst, substExpSubOne₂, substExpSubOne₂, subst_comp_subst_apply hE hs]
  unfold AbsoluteGrothendieck.DeterminantFactorization.push
  have hg := hasSubst_of_constantCoeff_zero (a := fun i : Fin 1 => DeterminantFactorization.grp p (DeterminantFactorization.tw p 1 σ i) - 1) fun _ => constantCoeff_grp_sub_one _
  rw [map_subst hg, subst_comp_subst_apply (hg.map _) hE]
  congr 1
  funext i
  rw [map_sub, map_one, ← coe_substAlgHom hE, ← coe_substAlgHom hs, map_sub, map_sub, map_one, map_one,
    coe_substAlgHom, coe_substAlgHom, map_grp_eq_exp_sum_log, subst_mvPowerSeriesExp (fun _ => constantCoeff_exp_X_sub_one) (by simp [constantCoeff_coordinateLog]),
    subst_mvPowerSeriesExp hc (by simp), subst_sum_C_mul (fun _ => constantCoeff_exp_X_sub_one), subst_X hs, Fin.sum_univ_one, ← mvPowerSeriesLog_one_add_X,
    subst_mvPowerSeriesLog (fun _ => constantCoeff_exp_X_sub_one) (by simp), ← coe_substAlgHom hE, map_add, map_one, substAlgHom_X, add_sub_cancel,
    mvPowerSeriesLog_exp (by simp), Subsingleton.elim i 0, Pi.smul_apply', smul_eq_C_mul]
  simp [AbsoluteGrothendieck.DeterminantFactorization.tw]

theorem continuousOn_coeff_substExpSubOne {H : Subgroup (padicInertiaSubgroup p)} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p 1} (hν : AbsoluteGrothendieck.DeterminantFactorization.Cont p H ν)
    (I : Fin 1 →₀ ℕ) : ContinuousOn (fun σ => coeff I (substExpSubOne₂ (ν σ))) H := by
  have hE := hasSubst_of_constantCoeff_zero (a := fun _ : Fin 1 =>
    mvPowerSeriesExp (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - 1) fun _ => constantCoeff_exp_X_sub_one
  have hfin : (Function.support fun J : Fin 1 →₀ ℕ => coeff I (J.prod fun _ n =>
      (mvPowerSeriesExp (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - 1) ^ n)).Finite :=
    (coeff_subst_finite hE (R := ℂ_[p]) (fun _ => (1 : ℂ_[p])) I).subset fun J hJ h0 =>
      hJ ((one_smul ℂ_[p] _).symm.trans h0)
  have hι : Continuous (rankOneBaseCp p).ι := by
    rw [show ⇑(rankOneBaseCp p).ι = GaussFieldAbelConverse.zc p from funext GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
    exact AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂.comp continuous_subtype_val
  refine (continuousOn_finsetSum hfin.toFinset fun J _ => ((hι.comp_continuousOn (hν J)).mul
    (continuousOn_const (c := coeff I (J.prod fun _ n =>
      (mvPowerSeriesExp (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - 1) ^ n))))).congr fun σ _ => ?_
  simp only
  rw [substExpSubOne₂, coeff_subst hE, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
  · rfl
  · intro J hJ
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    apply hJ
    simp only [h0, smul_zero]

theorem exists_series_of_tateTwist_cocycle (hp3 : 3 ≤ p) (h1c : AbsoluteGrothendieck.GaussFieldAbelConverse.TateTwistH1VanishingCp) {H : Subgroup (padicInertiaSubgroup p)}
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
