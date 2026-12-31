import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.PowerSeriesOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenEquivariance.Main


namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

theorem exists_senOperator_powerSeries_atEveryPrime (p : ℕ) [Fact p.Prime] (hp3 : 2 ≤ p) (d e : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (hHT : openActionHodgeTateData p d e act c up) (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (hG : GalQ p act H0 U True) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ)
      (c' : ℝ), isSenOperatorOnSeries p d e act c up H0 H1 U T0 n1 c' := by
  obtain ⟨⟨hH0, hHG⟩, -, hcocG, hcontG, -⟩ := hG
  obtain ⟨th0, u0, hL0⟩ := exists_logarithmIdentity_solution hHT
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    exact exists_senOperator_rank_zero H0 U hH0 ⟨th0, u0, hL0⟩
  have hp2 : 2 ≤ p := by omega
  set Cb := AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p
  set TD := AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2 with hTD
  have hCl : TiltCongruentCocyclesDerivatives p TD :=
    AbsoluteGrothendieck.SenDataFromTilt.Claim.tiltCongruentCocyclesDerivatives_of_pieces_atEveryPrime AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis_atEveryPrime (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
      (AbsoluteGrothendieck.SenDataFromTilt.Top.derivative_eq_zero_of_fixed_by_open_subgroup_atEveryPrime p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData_atEveryPrime p hp3 TD) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3))
      hp3 TD
  obtain ⟨hv0, hv1, hcn, -, hmem, hmono, hcof⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds_atEveryPrime p hp3 Cb TD
  set vb : Cb := TD.eps 0 - 1 with hvb
  set a : padicInertiaSubgroup p → Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℤ_[p] :=
    fun σ => Matrix.of (openActionMatrixEntry p act σ) with hadef
  have hY : isSubstAction (semilinearSeriesAction₂ p act) a := fun _ _ => rfl
  have ha : ∀ σ ∈ H0, ∀ τ ∈ H0, a (σ * τ) = a τ * a σ := fun σ hσ τ hτ =>
    of_openActionMatrixEntry_mul act hHT.1 σ τ (hHG hσ) (hHG hτ)
  have ha1 : a 1 = 1 := actionMatrix_one_eq_one act hHT.1
  have haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℤ_[p]) i j :=
    fun k => (eventually_dvd_openActionMatrixEntry_sub_one act hHT.1 hHT.2.1 k).mono fun σ hσ _ i j => hσ i j
  have hUcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ) :=
    fun σ hσ τ hτ => hcocG σ hσ τ hτ
  have hcoc := untiltCocycleMatrix_cocycle_bounds TD H0 a U vb ha haC hUcoc hcontG hv0 hv1
  have hcoc1 := untiltCocycleMatrix_cocycle_bounds_one TD H0 a vb ha haC hv0 hv1
  have : Nonempty (Fin R × (Fin (d + 1 + e) →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨cU, hcU⟩ := hCl (Fin R × (Fin (d + 1 + e) →₀ ℕ)) H0 (tiltCocycleMatrix p a U vb)
    (fun n => untiltCocycleMatrix p TD a U vb n) hH0 hcoc.1 hcoc.2.1 hcoc.2.2
  obtain ⟨c1, hc1⟩ := hCl (Fin 1 × (Fin (d + 1 + e) →₀ ℕ)) H0
    (tiltCocycleMatrix p a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p (d + 1 + e)))) vb)
    (fun n => untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p (d + 1 + e)))) vb n)
    hH0 hcoc1.1 hcoc1.2.1 hcoc1.2.2
  choose Θ hΘ using hcU
  choose Ε hΕ using hc1
  have hchi := chi_tendsto_one_and_sub_one_ne_zero (p := p)
  set cn : ℕ → ℂ_[p] := fun n => sharpRadiusElement p TD vb n with hcndef
  have hc01 : ∀ n, 0 < ‖cn n‖ ∧ ‖cn n‖ < 1 := fun n =>
    AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1
  have D : ∀ n, radiusDerivativeData (semilinearSeriesAction₂ p act) a H0 U (cn n) (Θ n) (Ε n) := fun n =>
    { hR := hR, hY := hY, hι := fun _ => rfl, hc0 := (hc01 n).1, hc1 := (hc01 n).2,
      hmul := isSubstAction_map_mul (semilinearSeriesAction₂ p act) hY,
      h1 := fun σ f hf => isSubstAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY (hc01 n).1 (hc01 n).2 σ f hf,
      hU := fun σ v hv i => cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY (hc01 n).1 (hc01 n).2 U σ v hv i,
      hχ := hchi.1, hχne := hchi.2, hTh := (hΘ n).1, hE := (hΕ n).1, dTh := (hΘ n).2.2,
      dE := (hΕ n).2.2 }
  set Tn : ℕ → Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)) := fun n => senOperatorMatrix (cn n) (Θ n)
    with hTn
  have hpinE : ∀ th u, isLogHodgeTateDecomposition p d e c up th u → ∀ n,
      isSenOperatorAtRadius (semilinearSeriesAction₂ p act) (senDerivation₂ p d e c th) (torsionPointRadius p n) H0 (cocyclePadicComplexCoeff U) (Tn n) := by
    intro th u hL n
    obtain ⟨hm, hadd, hsmul, hbd, hleib⟩ := log_derivation_E_bounded_derivation hHT hL (hc01 n).1 (hc01 n).2
    obtain ⟨hth, hu⟩ := logarithmSolution_mem_tateAlgebraEqualRadius hHT hL (hc01 n).1 (hc01 n).2
    have hEe := senDerivative_eq_bounded_derivation (D n) hH0 hm hadd hsmul hbd hleib (Fin.append th u)
      (fun k => Fin.addCases (fun j => by rw [Fin.append_left]; exact hth j)
        (fun l => by rw [Fin.append_right]; exact hu l) k)
      (isUnit_det_linearPart_logarithmSolution_via_jacobian hHT hL)
      (fun k => Fin.addCases
        (fun j => Or.inl ⟨fun σ hσ => by rw [Fin.append_left]; exact (action_logarithmSolution_eq_cyclotomic hHT hL σ (hHG hσ)).1 j,
          by rw [Fin.append_left]; exact (derivation_E_logarithmSolution hHT hL).1 j⟩)
        (fun l => Or.inr ⟨fun σ hσ => by rw [Fin.append_right]; exact (action_logarithmSolution_eq_cyclotomic hHT hL σ (hHG hσ)).2 l,
          by rw [Fin.append_right]; exact (derivation_E_logarithmSolution hHT hL).2 l⟩) k)
    have := isSenOperatorAtRadius_senOperatorMatrix (D n) hEe
    rwa [hcn n] at this
  have hTmem : ∀ n i j, Tn n i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p n) := by
    intro n i j
    have := (senOperatorMatrix_mem (D n) i j).1
    rwa [hcn n] at this
  have hTg : ∀ n i j, polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p n) (Tn n i j) ≤
      (p : ℝ) ^ ((n : ℝ) + cU) := by
    intro n i j
    have := (senOperatorMatrix_mem (D n) i j).2
    rw [hcn n] at this
    exact this.trans (hΘ n).2.1
  have hrpos : ∀ n, 0 < torsionPointRadius p n := fun n => by rw [← hcn n]; exact (hc01 n).1
  have heq : ∀ n, Tn 0 = Tn n := by
    intro n
    refine isSenOperatorAtRadius_unique (semilinearSeriesAction₂ p act) (hrpos 0) (hmono 0 n (Nat.zero_le n)) H0 (cocyclePadicComplexCoeff U) ?_
      (hTmem 0) (hTmem n) (hpinE th0 u0 hL0 0) (hpinE th0 u0 hL0 n)
    intro σ v hv i
    rw [← hcn n] at hv ⊢
    exact cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY (hc01 n).1 (hc01 n).2 U σ v hv i
  have hradpos : ∀ r ∈ admissibleNormRadii ℂ_[p] p, 0 < r := by
    intro r hr
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hr.1
  have hTall : ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, Tn 0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := by
    intro r hr i j
    obtain ⟨n, hn⟩ := hcof r hr
    rw [heq n]
    exact (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le (hradpos r hr) hn (hTmem n i j)).1
  refine ⟨H0, Tn 0, 0, cU, hH0, le_rfl, hTall, ?_, ⟨th0, u0, hL0⟩, fun th u hL => ⟨?_, fun n => ?_⟩⟩
  · intro n _ i j
    rw [heq n]
    exact hTg n i j
  · intro σ hσ
    obtain ⟨hm, -, -, -, -⟩ := log_derivation_E_bounded_derivation hHT hL (hc01 0).1 (hc01 0).2
    have hT0 : ∀ i j, Tn 0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ‖cn 0‖ := by
      rw [hcn 0]; exact hTmem 0
    have hP0 : isSenOperatorAtRadius (semilinearSeriesAction₂ p act) (senDerivation₂ p d e c th) ‖cn 0‖ H0 (cocyclePadicComplexCoeff U) (Tn 0) := by
      rw [hcn 0]; exact hpinE th u hL 0
    exact cocycle_mul_map_senOperator_eq_derivation_add (D 0) ha ha1 hUcoc senOperatorE_map_add senOperatorE_mul hm
      (fun τ hτ f hf => action_commutes_with_derivation_E hHT hL (hc01 0).1 (hc01 0).2 τ (hHG hτ) f hf) hT0 hP0 σ hσ
  · rw [senPinning_iff_isSenOperatorAtRadius, heq n]
    exact hpinE th u hL n

theorem senMatrixExists_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : SenMatrixExists₃AtEveryPrime p := by
  intro hp3 d e R act c up hHT H0 U hG
  obtain ⟨H1, T, n1, c', hS⟩ := exists_senOperator_powerSeries_atEveryPrime p hp3 d e act c up hHT R H0 U hG
  exact ⟨T, hHT, H0, H1, n1, c', hG, hS⟩

theorem senMatrixDependsOnGerm_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : SenMatrixDependsOnGermAtEveryPrime p := by
  intro hp3 d e R act c up U T U' T' ⟨hHT, H0, H1, n1, c1, _, hS⟩ ⟨_, H0', H1', n1', c1', _, hS'⟩ H hH hU
  exact SenEquivariance.eq_uniq_atEveryPrime p hp3 d e act c up hHT R H0 H1 H0' H1' H U U' T T' n1 n1' c1 c1' hS hS' hH hU

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
