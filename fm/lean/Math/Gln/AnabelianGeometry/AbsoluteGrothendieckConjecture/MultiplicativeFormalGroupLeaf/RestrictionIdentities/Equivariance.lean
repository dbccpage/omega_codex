import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.LogExpSubstitution

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem k_act_mono (n : ℕ) (σ : G) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    levelRestriction P n (ainfAction (rankOneBase P) σ ((rankOneBase P).mono a f)) =
      formalActionOnSeries P σ (levelRestriction P n ((rankOneBase P).mono a f)) := by
  have hs : MvPowerSeries.HasSubst
      (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries) :=
    hasSubst_baseScaledLogFamily P n
  set χ := ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) with hχ
  have hB : padicBinomialSeries₂ (rankOneBase P).ι χ = expMulLog ((rankOneBase P).ι χ) := (expMulLog_int _ _).symm
  rw [ainfAction_mono₂, levelRestriction_mono₂, levelRestriction_mono₂, map_mul, formalActionOnSeries_apply, formalActionOnSeries_apply,
    hB, map_expMulLog, expMulLog_subst_expMulLog_sub_one]
  have hE : (p : Cp) ^ n * P.ιq ((rankOneBase P).act σ a ⟨0, Nat.zero_lt_one⟩) =
      (rankOneBase P).ι χ * (MulSemiringAction.toRingHom G Cp σ)
        ((p : Cp) ^ n * P.ιq (a ⟨0, Nat.zero_lt_one⟩)) := by
    have h1 : (rankOneBase P).act σ a ⟨0, Nat.zero_lt_one⟩ =
        ((χ : ℤ_[p]) : ℚ_[p]) * a ⟨0, Nat.zero_lt_one⟩ := rfl
    have h2 : (rankOneBase P).ι χ = P.ιq ((χ : ℤ_[p]) : ℚ_[p]) := rfl
    rw [h1, h2, map_mul, map_mul, map_pow, map_natCast, MulSemiringAction.toRingHom_apply,
      P.ιq_fix]
    ring
  have hL : MvPowerSeries.subst
      (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries)
      ((rankOneBase P).semilinearActPowerSeries σ f) =
      MvPowerSeries.subst
        (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n * (rankOneBase P).ι χ) * logOneAddSeries)
        (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) f) := by
    rw [← twistedPowerSeriesActionHom_eq, twistedPowerSeriesActionHom, RingHom.comp_apply, MvPowerSeries.rescale_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.smul_X _) hs]
    congr 1
    funext i
    rw [Pi.smul_apply', ← MvPowerSeries.coe_substAlgHom hs, map_smul,
      MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X hs, Subsingleton.elim i 0]
    rw [show characterScaling (rankOneBase P) σ 0 = (rankOneBase P).ι χ from by
      simp only [characterScaling, Function.update_self]; rfl]
    rw [MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_comm ((rankOneBase P).ι χ)]
  have hR : MvPowerSeries.subst (fun _ : Fin 1 => expMulLog ((rankOneBase P).ι χ) - 1)
      (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ)
        (MvPowerSeries.subst
          (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries) f)) =
      MvPowerSeries.subst
        (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n * (rankOneBase P).ι χ) * logOneAddSeries)
        (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) f) := by
    rw [MvPowerSeries.map_subst hs,
      MvPowerSeries.subst_comp_subst_apply (hs.map _) (hasSubst_E _)]
    congr 1
    funext i
    rw [map_mul, MvPowerSeries.map_C, map_logOneAddSeries, map_pow, map_natCast]
    exact CL_E _ _
  rw [hE, hL, hR]

theorem levelRestriction_ainfAction (n : ℕ) (σ : G) (x : (rankOneBase P).Ainf) :
    levelRestriction P n (ainfAction (rankOneBase P) σ x) = formalActionOnSeries P σ (levelRestriction P n x) := by
  have h : (levelRestriction P n).comp (ainfAction (rankOneBase P) σ).toRingHom =
      (formalActionOnSeries P σ).comp (levelRestriction P n) := by
    apply Ideal.Quotient.ringHom_ext
    apply AddMonoidAlgebra.ringHom_ext <;> intro _ <;>
      exact k_act_mono P n σ _ _
  exact RingHom.congr_fun h x

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
