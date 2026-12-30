import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.PinnedOperatorCommutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.PinnedOperatorUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.DerivationEquivariance

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

theorem exists_isSenOperatorPowerSeries_rank_zero {p : ℕ} [Fact p.Prime] {d e : ℕ}
    {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin 0) (Fin 0) (padicIntMvPowerSeries p (d + 1 + e)))
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hth : ∃ th u, isLogHodgeTateDecomposition p d e c up th u) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (T0 : Matrix (Fin 0) (Fin 0) (padicComplexPowerSeries p (d + 1 + e))) (n1 : ℕ)
      (c' : ℝ), isSenOperatorPowerSeries p d e act c up H0 H1 U T0 n1 c' := by
  refine ⟨H0, 0, 0, 0, hH0, le_rfl, fun _ _ i => i.elim0, fun _ _ i => i.elim0, hth,
    fun th u _ => ⟨fun _ _ => Subsingleton.elim _ _, fun n => ⟨?_, ?_⟩⟩⟩
  · intro v w _
    funext i
    exact i.elim0
  · intro v _ ε hε
    refine ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
    simp only [vectorGaussNorm, Real.iSup_of_isEmpty]
    exact hε

theorem existsSenOperatorOnPowerSeries_holds : ExistsSenOperatorOnPowerSeries := by
  intro p _ hp3 d e act c up hHT R H0 U hG
  obtain ⟨hH0, -, hcocG, hcontG, -⟩ := hG
  obtain ⟨th0, u0, hL0⟩ := exists_logCoordinates hHT
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    exact exists_isSenOperatorPowerSeries_rank_zero H0 U hH0 ⟨th0, u0, hL0⟩
  have hp2 : p ≠ 2 := by omega
  set Cb := AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p
  set TD := AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2 with hTD
  have hCl : TiltCongruentCocyclesDerivatives p TD :=
    AbsoluteGrothendieck.SenDataFromTilt.Claim.tiltCongruentCocyclesDerivatives_of_pieces AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)
      (AbsoluteGrothendieck.SenDataFromTilt.Top.derivative_eq_zero_of_fixed_by_open_subgroup p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 TD) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3))
      hp3 TD
  obtain ⟨hv0, hv1, hcn, -, hmem, hmono, hcof⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds p hp3 Cb TD
  set vb : Cb := TD.eps 0 - 1 with hvb
  set a : padicInertiaSubgroup p → Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℤ_[p] :=
    fun σ => Matrix.of (latticeActionMatrixEntry p act σ) with hadef
  have hY : isSubstAction (inertiaPowerSeriesAction p act) a := fun _ _ => rfl
  have ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ := fun σ τ => latticeActionMatrix_mul act hHT.1 σ τ
  have ha1 : a 1 = 1 := actionMatrix_one act hHT.1
  have haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℤ_[p]) i j :=
    fun k => (latticeActionMatrix_eventually_congr_one act hHT.1 hHT.2.1 k).mono fun σ hσ _ i j => hσ i j
  have hUcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ) :=
    fun σ hσ τ hτ => hcocG σ hσ τ hτ
  have hcoc := untiltCocycleMatrix_cocycle_bounds TD H0 a U vb (fun σ _ τ _ => ha σ τ) haC hUcoc hcontG hv0 hv1
  have hcoc1 := untiltCocycleMatrix_cocycle_bounds_one TD H0 a vb (fun σ _ τ _ => ha σ τ) haC hv0 hv1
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
  have D : ∀ n, radiusDerivativeData (inertiaPowerSeriesAction p act) a H0 U (cn n) (Θ n) (Ε n) := fun n =>
    { hR := hR, hY := hY, hι := fun _ => rfl, hc0 := (hc01 n).1, hc1 := (hc01 n).2,
      hmul := isSubstAction_map_mul (inertiaPowerSeriesAction p act) hY,
      h1 := fun σ f hf => isSubstAction_mem_tateAlgebraEqualRadius (inertiaPowerSeriesAction p act) hY (hc01 n).1 (hc01 n).2 σ f hf,
      hU := fun σ v hv i => cocycleTwistedAction_mem_tateAlgebraEqualRadius (inertiaPowerSeriesAction p act) hY (hc01 n).1 (hc01 n).2 U σ v hv i,
      hχ := hchi.1, hχne := hchi.2, hTh := (hΘ n).1, hE := (hΕ n).1, dTh := (hΘ n).2.2,
      dE := (hΕ n).2.2 }
  set Tn : ℕ → Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)) := fun n => senOperatorMatrix (cn n) (Θ n)
    with hTn
  have hpinE : ∀ th u, isLogHodgeTateDecomposition p d e c up th u → ∀ n,
      isSenOperatorAtRadius (inertiaPowerSeriesAction p act) (senDerivation₂ p d e c th) (torsionPointRadius p n) H0 (cocyclePadicComplexCoeff U) (Tn n) := by
    intro th u hL n
    obtain ⟨hm, hadd, hsmul, hbd, hleib⟩ := log_senOperatorE_bounded_derivation hHT hL (hc01 n).1 (hc01 n).2
    obtain ⟨hth, hu⟩ := logCoordinates_mem_tateAlgebra hHT hL (hc01 n).1 (hc01 n).2
    have hEe := functionDerivative_eq_of_bounded_derivation (D n) hH0 hm hadd hsmul hbd hleib (Fin.append th u)
      (fun k => Fin.addCases (fun j => by rw [Fin.append_left]; exact hth j)
        (fun l => by rw [Fin.append_right]; exact hu l) k)
      (logCoordinates_jacobian_invertible hHT hL)
      (fun k => Fin.addCases
        (fun j => Or.inl ⟨fun σ => by rw [Fin.append_left]; exact (action_logCoordinates hHT hL σ).1 j,
          by rw [Fin.append_left]; exact (senOperatorE_logCoordinates hHT hL).1 j⟩)
        (fun l => Or.inr ⟨fun σ => by rw [Fin.append_right]; exact (action_logCoordinates hHT hL σ).2 l,
          by rw [Fin.append_right]; exact (senOperatorE_logCoordinates hHT hL).2 l⟩) k)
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
    refine isSenOperatorAtRadius_unique (inertiaPowerSeriesAction p act) (hrpos 0) (hmono 0 n (Nat.zero_le n)) H0 (cocyclePadicComplexCoeff U) ?_
      (hTmem 0) (hTmem n) (hpinE th0 u0 hL0 0) (hpinE th0 u0 hL0 n)
    intro σ v hv i
    rw [← hcn n] at hv ⊢
    exact cocycleTwistedAction_mem_tateAlgebraEqualRadius (inertiaPowerSeriesAction p act) hY (hc01 n).1 (hc01 n).2 U σ v hv i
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
    obtain ⟨hm, -, -, -, -⟩ := log_senOperatorE_bounded_derivation hHT hL (hc01 0).1 (hc01 0).2
    have hT0 : ∀ i j, Tn 0 i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) ‖cn 0‖ := by
      rw [hcn 0]; exact hTmem 0
    have hP0 : isSenOperatorAtRadius (inertiaPowerSeriesAction p act) (senDerivation₂ p d e c th) ‖cn 0‖ H0 (cocyclePadicComplexCoeff U) (Tn 0) := by
      rw [hcn 0]; exact hpinE th u hL 0
    exact cocycle_mul_map_senOperator_eq (D 0) ha ha1 hUcoc senOperatorE_map_add senOperatorE_mul hm
      (fun τ _ f hf => action_senOperatorE_comm hHT hL (hc01 0).1 (hc01 0).2 τ f hf) hT0 hP0 σ hσ
  · rw [PinA_iff, heq n]
    exact hpinE th u hL n

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
