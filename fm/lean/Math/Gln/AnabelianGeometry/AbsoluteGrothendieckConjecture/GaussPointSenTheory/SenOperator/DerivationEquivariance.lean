import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmicCoordinates

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Act

variable {p : ℕ} [Fact p.Prime]

theorem chi_tendsto_one_and_sub_one_ne_zero :
    Tendsto (fun σ : padicInertiaSubgroup p => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0) ∧
      ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0 := by
  have hn : ∀ x : ℤ_[p], ‖(rankOneBaseCp p).ι x‖ = ‖x‖ := fun x => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm x
  refine ⟨?_, fun σ hσ h0 => ?_⟩
  · simp only [hn]
    have hc : Continuous fun σ : padicInertiaSubgroup p => inertiaCyclotomicCharVal p σ := inertiaCyclotomicChar_cont
    have ht := ((hc.sub (continuous_const (y := (1 : ℤ_[p])))).norm).tendsto 1
    simpa [inertiaCyclotomicCharVal] using ht
  · have := hn (inertiaCyclotomicCharVal p σ - 1)
    rw [h0, norm_zero] at this
    exact hσ (sub_eq_zero.1 (norm_eq_zero.1 this.symm))

theorem chi_inv_mul_chi (τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p τ⁻¹ * inertiaCyclotomicCharVal p τ = 1 := by
  show ((inertiaCyclotomicChar p τ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((inertiaCyclotomicChar p τ : ℤ_[p]ˣ) : ℤ_[p]) = 1
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

theorem actionMatrix_one {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) :
    Matrix.of (latticeActionMatrixEntry p act 1) = 1 := by
  ext i j
  apply Subtype.ext
  have hh := coe_latticeActionMatrix act hint 1 i j
  rw [map_one] at hh
  change ((latticeActionMatrixEntry p act 1 i j : ℤ_[p]) : ℚ_[p]) = (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) j at hh
  rw [show ((latticeActionMatrixEntry p act 1 i j : ℤ_[p]) : ℚ_[p]) =
    (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (latticeActionMatrixEntry p act 1 i j) from rfl] at hh
  show (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (latticeActionMatrixEntry p act 1 i j) =
    (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) ((1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)
  rw [hh]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Pi.single_eq_of_ne (Ne.symm hij), Matrix.one_apply_ne hij, map_zero]

variable {d e : ℕ} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}

theorem senOperatorE_map_add (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f + f') = senDerivation₂ p d e c th f + senDerivation₂ p d e c th f' := by
  unfold senDerivation₂
  simp only [map_add, mul_add, Finset.sum_add_distrib]

theorem senOperatorE_mul (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f * f') = senDerivation₂ p d e c th f * f' + f * senDerivation₂ p d e c th f' := by
  unfold senDerivation₂
  simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  exact (add_comm _ _).trans (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring))

theorem action_senOperatorE_comm {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hHT : isHodgeTateDatum p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up th u) {cc : ℂ_[p]}
    (hc0 : 0 < ‖cc‖) (hc1 : ‖cc‖ < 1) (τ : padicInertiaSubgroup p) :
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ‖cc‖,
      inertiaPowerSeriesAction p act τ (senDerivation₂ p d e c th f) = senDerivation₂ p d e c th (inertiaPowerSeriesAction p act τ f) := by
  set a : padicInertiaSubgroup p → Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℤ_[p] :=
    fun σ => Matrix.of (latticeActionMatrixEntry p act σ) with hadef
  have hY : isSubstAction (inertiaPowerSeriesAction p act) a := fun _ _ => rfl
  have ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ := fun σ τ => latticeActionMatrix_mul act hHT.1 σ τ
  have ha1 : a 1 = 1 := actionMatrix_one act hHT.1
  obtain ⟨hmem, hadd, hsmul, ⟨Cd, hCd⟩, hleib⟩ := log_senOperatorE_bounded_derivation hHT hL hc0 hc1
  have hYadd : ∀ σ f f', inertiaPowerSeriesAction p act σ (f + f') = inertiaPowerSeriesAction p act σ f + inertiaPowerSeriesAction p act σ f' := fun σ f f' => by
    rw [substActionRingHom_apply hY, map_add, ← substActionRingHom_apply hY, ← substActionRingHom_apply hY]
  have hYsub : ∀ σ f f', inertiaPowerSeriesAction p act σ (f - f') = inertiaPowerSeriesAction p act σ f - inertiaPowerSeriesAction p act σ f' := fun σ f f' => by
    rw [substActionRingHom_apply hY, map_sub, ← substActionRingHom_apply hY, ← substActionRingHom_apply hY]
  have hYmul : ∀ σ f f', inertiaPowerSeriesAction p act σ (f * f') = inertiaPowerSeriesAction p act σ f * inertiaPowerSeriesAction p act σ f' := fun σ f f' => by
    rw [substActionRingHom_apply hY, map_mul, ← substActionRingHom_apply hY, ← substActionRingHom_apply hY]
  have hY0 : ∀ σ, inertiaPowerSeriesAction p act σ 0 = 0 := fun σ => by rw [substActionRingHom_apply hY, map_zero]
  have hYC : ∀ σ (b : ℂ_[p]) f, inertiaPowerSeriesAction p act σ (C b * f) = C (σ • b) * inertiaPowerSeriesAction p act σ f := fun σ b f => by
    rw [hYmul, substAction_C hY]
  have hinv1 : ∀ f, inertiaPowerSeriesAction p act τ (inertiaPowerSeriesAction p act τ⁻¹ f) = f := fun f => by
    rw [← substAction_mul hY ha, mul_inv_cancel, substAction_one hY ha1]
  have hinv2 : ∀ f, inertiaPowerSeriesAction p act τ⁻¹ (inertiaPowerSeriesAction p act τ f) = f := fun f => by
    rw [← substAction_mul hY ha, inv_mul_cancel, substAction_one hY ha1]
  have hbdY := fun σ f hf => gaussNorm_substAction_le hY hc0 hc1 σ f hf
  obtain ⟨hth, hu⟩ := (logCoordinates_mem_tateAlgebra hHT hL hc0 hc1)
  obtain ⟨hEth, hEu⟩ := senOperatorE_logCoordinates hHT hL
  have hz := bounded_derivation_eq_zero_of_coordinates hc0 hc1 (fun f => inertiaPowerSeriesAction p act τ (senDerivation₂ p d e c th (inertiaPowerSeriesAction p act τ⁻¹ f)) - senDerivation₂ p d e c th f)
    (fun f hf => Subring.sub_mem _ ((hbdY τ _ (hmem _ (hbdY τ⁻¹ f hf).1)).1) (hmem f hf))
    (fun f hf f' hf' => by
      rw [hYadd, hadd _ (hbdY τ⁻¹ f hf).1 _ (hbdY τ⁻¹ f' hf').1, hYadd, hadd f hf f' hf']
      abel)
    (fun b f hf => by
      rw [hYC, hsmul _ _ (hbdY τ⁻¹ f hf).1, hYC]
      have hb : τ • τ⁻¹ • b = b := smul_inv_smul τ b
      rw [hb, hsmul b f hf, mul_sub])
    ⟨max Cd 0, fun f hf => by
      have hg0 := polyradiusGaussNorm_nonneg (fun _ : Fin (d + 1 + e) => ‖cc‖) f
      have hm1 := (hbdY τ⁻¹ f hf)
      have hm2 := hbdY τ _ (hmem _ hm1.1)
      refine (der_gauss_sub hc0 hm2.1 (hmem f hf)).trans (max_le ?_ ?_)
      · refine hm2.2.trans ((hCd _ hm1.1).trans ?_)
        refine (mul_le_mul_of_nonneg_right (le_max_left Cd 0)
          (polyradiusGaussNorm_nonneg _ _)).trans ?_
        exact mul_le_mul_of_nonneg_left hm1.2 (le_max_right _ _)
      · exact (hCd f hf).trans (mul_le_mul_of_nonneg_right (le_max_left Cd 0) hg0)⟩
    (fun f hf f' hf' => by
      rw [hYmul, hleib _ (hbdY τ⁻¹ f hf).1 _ (hbdY τ⁻¹ f' hf').1, hYadd, hYmul, hYmul, hinv1, hinv1,
        hleib f hf f' hf']
      ring)
    (Fin.append th u) (fun k => Fin.addCases (fun j => by rw [Fin.append_left]; exact hth j)
      (fun l => by rw [Fin.append_right]; exact hu l) k)
    (logCoordinates_jacobian_invertible hHT hL)
    (fun k => Fin.addCases (fun j => by
        simp only [Fin.append_left]
        rw [(action_logCoordinates hHT hL τ⁻¹).1 j, hsmul _ _ (hth j), hEth j, hYC, (action_logCoordinates hHT hL τ).1 j,
          ← mul_assoc, ← map_mul C]
        have e1 : τ • (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p τ⁻¹) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p τ⁻¹) :=
          inertia_toRingHom_fixes_padicInt τ _
        rw [e1, ← map_mul, chi_inv_mul_chi, map_one, map_one, one_mul, sub_self])
      (fun l => by
        simp only [Fin.append_right]
        rw [(action_logCoordinates hHT hL τ⁻¹).2 l, hEu l, hY0, sub_self]) k)
  intro f hf
  have := hz (inertiaPowerSeriesAction p act τ f) (hbdY τ f hf).1
  rw [hinv2] at this
  exact sub_eq_zero.1 this

end Act

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
