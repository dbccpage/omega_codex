import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.ModuleFunctionPairing

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem vectorAction_sum_C_mul {R N : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (a : Fin N → ℂ_[p]) (V : Fin N → Fin R → padicComplexPowerSeries p h) (r : Fin R) :
    semilinearVectorAction₂ p act U σ (fun r => ∑ q, C (a q) * V q r) r = ∑ q, C (σ • a q) * semilinearVectorAction₂ p act U σ (V q) r := by
  unfold semilinearVectorAction₂
  simp only [Matrix.mulVec, dotProduct, actA_sum, seriesAction_mul, seriesAction_C₂, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem equivariant_map_commutes_with_theta : AbsoluteGrothendieck.W71.EquivariantMapCommutesTheta p := by
  intro hp3 d e R act c up U T hB H φ hH hφ t u hL r
  classical
  set F : Fin R → padicComplexPowerSeries p (d + 1 + e) := fun r => MvPowerSeries.map (rankOneBaseCp p).ι (φ r) with hFdef
  have hzc : ∀ r, MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (φ r) = F r := fun r => rfl
  set G : Fin R → padicComplexPowerSeries p (d + 1 + e) := fun l => senDerivation₂ p d e c t (F l) - ∑ r, T r l * F r with hGdef
  suffices hG : ∀ l, G l = 0 by
    have := hG r
    rw [hGdef, sub_eq_zero] at this
    simp only [hzc]
    rw [this]
  intro l0
  ext I
  rw [map_zero]
  set k := multiIndexTotalDegree I with hk
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  obtain ⟨Hz, hHzo, -, -, Nk, Kk, cc, mm, w, -, heigJ, hspanJ⟩ :=
    hGal.2.2.2.2 (0 + 1) (0 : Fin (d + 1 + e) → ℂ_[p]) (fun i => by simp) k
  set M : Fin Nk → Fin R → padicComplexPowerSeries p (d + 1 + e) :=
    fun l r => ∑ q, C (cc l q) * MvPowerSeries.map (rankOneBaseCp p).ι (mm l q r) with hMdef
  have hH' : IsOpen ((H ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hHzo
  have hMσ : ∀ σ ∈ Hz, ∀ l r, mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U σ (M l) r -
      C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * M l r) := by
    intro σ hσ l r' J hJ
    have hE := congrFun (congrFun (heigJ σ hσ l) r') J
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hJ, integral_taylor_zero_eq_iota_coeff] at hE
    rw [map_sub, coeff_C_mul, sub_eq_zero, hMdef, vectorAction_sum_C_mul]
    simp only [semilinearVectorAction_map_iota, map_sum, coeff_C_mul, coeff_map]
    exact hE
  have hMJ : ∀ l r', mvSeriesVanishesToOrder k ((senDerivation₂ p d e c t (M l r') + T.mulVec (M l) r') - C ((w l : ℕ) : ℂ_[p]) * M l r') := by
    intro l r' J hJ
    have hyp : ∀ σ ∈ H ⊓ Hz, ∀ r I, multiIndexTotalDegree I ≤ k → coeff I (semilinearVectorAction₂ p act U σ (M l) r) =
        chi p (σ : padicAbsGaloisGroup p) ^ ((w l : ℕ) : ℤ) * coeff I (M l r) := by
      intro σ hσ r I hI
      rw [Z_coeff_eq k (hMσ σ hσ.2 l r) hI, coeff_C_mul, zpow_natCast, chi_inertia_eq_iota_chi]
    have := thetaEigenvalueOnJets_at_one hp3 d e R act c up U T ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ (H ⊓ Hz) (M l) (w l) k hH'
      hyp t u hL r' J hJ
    rw [map_sub, coeff_C_mul, this]
    push_cast
    ring
  have hFσ : ∀ σ ∈ H, ∀ r, semilinearSeriesAction₂ p act σ (F r) = ∑ l, cocycleOverPadicComplex p U σ l r * F l := by
    intro σ hσ r
    rw [hFdef, semilinearSeriesAction_map_iota, ← hφ σ hσ r, map_sum]
    simp only [map_mul, cocycleOverPadicComplex, Matrix.map_apply]
  have hPσ : ∀ σ ∈ H, ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      semilinearSeriesAction₂ p act σ (∑ r, F r * v r) = ∑ r, F r * semilinearVectorAction₂ p act U σ v r := by
    intro σ hσ v
    rw [actA_sum]
    simp only [seriesAction_mul, hFσ σ hσ, semilinearVectorAction₂, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have hMF : ∀ l, mvSeriesVanishesToOrder k (senDerivation₂ p d e c t (∑ r, F r * M l r) - C ((w l : ℕ) : ℂ_[p]) * ∑ r, F r * M l r) := by
    intro l J hJ
    have hyp : ∀ σ ∈ H ⊓ Hz, ∀ I, multiIndexTotalDegree I ≤ k → coeff I (semilinearSeriesAction₂ p act σ (∑ r, F r * M l r)) =
        chi p (σ : padicAbsGaloisGroup p) ^ ((w l : ℕ) : ℤ) * coeff I (∑ r, F r * M l r) := by
      intro σ hσ I hI
      have hd : mvSeriesVanishesToOrder k (semilinearSeriesAction₂ p act σ (∑ r, F r * M l r) -
          C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * ∑ r, F r * M l r) := by
        rw [hPσ σ hσ.1, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine mvSeriesVanishesToOrder_sum k _ _ fun r => ?_
        have : F r * semilinearVectorAction₂ p act U σ (M l) r - C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * (F r * M l r) =
            F r * (semilinearVectorAction₂ p act U σ (M l) r - C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) * M l r) := by ring
        rw [this]
        exact mvSeriesVanishesToOrder_mul_left k _ _ (hMσ σ hσ.2 l r)
      rw [Z_coeff_eq k hd hI, coeff_C_mul, zpow_natCast, chi_inertia_eq_iota_chi]
    have := function_jets_eigenvalue_of_pure_weight hp3 d e act c up hHT (H ⊓ Hz) (∑ r, F r * M l r) (w l) k hH' hyp t u hL J hJ
    rw [map_sub, coeff_C_mul, this]
    push_cast
    ring
  have hQM : ∀ l, mvSeriesVanishesToOrder k (∑ l', G l' * M l l') := by
    intro l
    have hQ := senDerivation_pairing_sub_eq_sum c t T F (M l)
    simp only [hGdef] at hQ ⊢
    rw [← hQ]
    have : senDerivation₂ p d e c t (∑ r, F r * M l r) - ∑ r, F r * (senDerivation₂ p d e c t (M l r) + T.mulVec (M l) r) =
        (senDerivation₂ p d e c t (∑ r, F r * M l r) - C ((w l : ℕ) : ℂ_[p]) * ∑ r, F r * M l r) -
          ∑ r, F r * ((senDerivation₂ p d e c t (M l r) + T.mulVec (M l) r) - C ((w l : ℕ) : ℂ_[p]) * M l r) := by
      rw [Finset.mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib]
      have : ∀ r, F r * (C ((w l : ℕ) : ℂ_[p]) * M l r) = C ((w l : ℕ) : ℂ_[p]) * (F r * M l r) :=
        fun r => by ring
      simp only [this]
      ring
    rw [this]
    exact mvSeriesVanishesToOrder_sub k _ _ (hMF l) (mvSeriesVanishesToOrder_sum k _ _ fun r => mvSeriesVanishesToOrder_mul_left k _ _ (hMJ l r))
  set J0 : Fin R → (Fin (d + 1 + e) →₀ ℕ) → ℂ_[p] := fun r' I' =>
    if multiIndexTotalDegree I' ≤ k then coeff I' ((Pi.single l0 (1 : padicComplexPowerSeries p (d + 1 + e)) : Fin R → padicComplexPowerSeries p (d + 1 + e)) r') else 0 with hJ0
  have hsupp : ∀ r' I', k < multiIndexTotalDegree I' → J0 r' I' = 0 := fun r' I' hI' => by
    simp [hJ0, not_le.2 hI']
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hspanJ J0 hsupp)
  have hsp : ∀ r', mvSeriesVanishesToOrder k ((Pi.single l0 (1 : padicComplexPowerSeries p (d + 1 + e)) : Fin R → padicComplexPowerSeries p (d + 1 + e)) r' - ∑ l, C (a l) * M l r') := by
    intro r' I' hI'
    have := congrFun (congrFun ha r') I'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padicSeriesVecJet, if_pos hI', integral_taylor_zero_eq_iota_coeff, hJ0] at this
    rw [map_sub, sub_eq_zero, ← this, hMdef]
    simp only [map_sum, coeff_C_mul, coeff_map]
  have hfin : G l0 = ∑ r', G r' * ((Pi.single l0 (1 : padicComplexPowerSeries p (d + 1 + e)) : Fin R → padicComplexPowerSeries p (d + 1 + e)) r' - ∑ l, C (a l) * M l r') +
      ∑ l, C (a l) * ∑ r', G r' * M l r' := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun l r' => C (a l) * (G r' * M l r'))]
    have : ∀ r', ∑ l, G r' * (C (a l) * M l r') = ∑ l, C (a l) * (G r' * M l r') :=
      fun r' => Finset.sum_congr rfl fun l _ => by ring
    simp only [this, sub_add_cancel]
    rw [Finset.sum_eq_single l0 (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
      (fun hh => absurd (Finset.mem_univ l0) hh), Pi.single_eq_same, mul_one]
  have hZG : mvSeriesVanishesToOrder k (G l0) := by
    rw [hfin]
    exact mvSeriesVanishesToOrder_add k _ _ (mvSeriesVanishesToOrder_sum k _ _ fun r' => mvSeriesVanishesToOrder_mul_left k _ _ (hsp r'))
      (mvSeriesVanishesToOrder_sum k _ _ fun l => mvSeriesVanishesToOrder_mul_left k _ _ (hQM l))
  exact hZG I le_rfl

end
end AbsoluteGrothendieck.W71.Sn
