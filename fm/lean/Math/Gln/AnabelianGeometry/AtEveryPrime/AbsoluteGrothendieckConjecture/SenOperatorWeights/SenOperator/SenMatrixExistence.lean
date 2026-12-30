import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrixExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Theorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.ActionDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.SenMatrix

namespace AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_sen_matrix : SenMatrixExists₂AtEveryPrime p := by
  intro h R act N U hL hU
  have hp3 := hL.1
  set H0 := act.G with hyp171
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := act.G_open
  have hHG : H0 ≤ act.G := le_rfl
  obtain ⟨-, hcocG, hcontG⟩ := id hU
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    refine ⟨0, hL, hU, fun _ _ i => i.elim0, ⟨0, 0, fun _ _ i => i.elim0⟩, fun _ _ => Subsingleton.elim _ _,
      fun n => ⟨fun v w _ => funext fun i => i.elim0, fun v _ ε hε => ?_⟩⟩
    refine ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
    simp only [vectorGaussNorm, Real.iSup_of_isEmpty]
    exact hε
  have hp2 : 2 ≤ p := by omega
  set Cb := AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p
  set TD := AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2 with hTD
  have hCl : TiltCongruentCocyclesDerivatives p TD :=
    AbsoluteGrothendieck.SenDataFromTilt.Claim.tiltCongruentCocyclesDerivatives_of_pieces_atEveryPrime AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis_atEveryPrime (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3)
      (AbsoluteGrothendieck.SenDataFromTilt.Top.derivative_eq_zero_of_fixed_by_open_subgroup_atEveryPrime p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData_atEveryPrime p hp3 TD) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_two_le_atEveryPrime hp3))
      hp3 TD
  obtain ⟨hv0, hv1, hcn, -, hmem, hmono, hcof⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds_atEveryPrime p hp3 Cb TD
  set vb : Cb := TD.eps 0 - 1 with hvb
  set a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p] :=
    fun σ => Matrix.of (openActionMatrixEntry p act σ) with hadef
  have hY : isSubstAction (semilinearSeriesAction₂ p act) a := fun _ _ => rfl
  have ha : ∀ σ ∈ H0, ∀ τ ∈ H0, a (σ * τ) = a τ * a σ := fun σ hσ τ hτ =>
    of_openActionMatrixEntry_mul act hL.2.1 σ τ (hHG hσ) (hHG hτ)
  have ha1 : a 1 = 1 := actionMatrix_one_eq_one act hL.2.1
  have haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j :=
    fun k => (eventually_dvd_openActionMatrixEntry_sub_one act hL.2.1 (continuous_lattice_action hL) k).mono fun σ hσ _ i j => hσ i j
  have hUcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ) :=
    fun σ hσ τ hτ => hcocG σ hσ τ hτ
  have hcoc := untiltCocycleMatrix_cocycle_bounds TD H0 a U vb ha haC hUcoc hcontG hv0 hv1
  have hcoc1 := untiltCocycleMatrix_cocycle_bounds_one TD H0 a vb ha haC hv0 hv1
  have : Nonempty (Fin R × (Fin h →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨cU, hcU⟩ := hCl (Fin R × (Fin h →₀ ℕ)) H0 (tiltCocycleMatrix p a U vb)
    (fun n => untiltCocycleMatrix p TD a U vb n) hH0 hcoc.1 hcoc.2.1 hcoc.2.2
  obtain ⟨c1, hc1⟩ := hCl (Fin 1 × (Fin h →₀ ℕ)) H0
    (tiltCocycleMatrix p a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb)
    (fun n => untiltCocycleMatrix p TD a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) vb n)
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
  set Tn : ℕ → Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h) := fun n => senOperatorMatrix (cn n) (Θ n)
    with hTn
  have hpinE : ∀ n, isSenOperatorAtRadius (semilinearSeriesAction₂ p act) (LogarithmicVectorField p N) (torsionPointRadius p n) H0 (cocyclePadicComplexCoeff U) (Tn n) := by
    intro n
    have := isSenOperatorAtRadius_senOperatorMatrix (D n) (functionDerivative_eq_senDerivation hL (D n))
    rwa [hcn n] at this
  have hTmem : ∀ n i j, Tn n i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p n) := by
    intro n i j
    have := (senOperatorMatrix_mem (D n) i j).1
    rwa [hcn n] at this
  have hTg : ∀ n i j, polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p n) (Tn n i j) ≤
      (p : ℝ) ^ ((n : ℝ) + cU) := by
    intro n i j
    have := (senOperatorMatrix_mem (D n) i j).2
    rw [hcn n] at this
    exact this.trans (hΘ n).2.1
  have hrpos : ∀ n, 0 < torsionPointRadius p n := fun n => by rw [← hcn n]; exact (hc01 n).1
  have heq : ∀ n, Tn 0 = Tn n := by
    intro n
    refine isSenOperatorAtRadius_unique (semilinearSeriesAction₂ p act) (hrpos 0) (hmono 0 n (Nat.zero_le n)) H0 (cocyclePadicComplexCoeff U) ?_
      (hTmem 0) (hTmem n) (hpinE 0) (hpinE n)
    intro σ v hv i
    rw [← hcn n] at hv ⊢
    exact cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY (hc01 n).1 (hc01 n).2 U σ v hv i
  have hradpos : ∀ r ∈ admissibleNormRadii ℂ_[p] p, 0 < r := by
    intro r hr
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hr.1
  have hTall : ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, Tn 0 i j ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
    intro r hr i j
    obtain ⟨n, hn⟩ := hcof r hr
    rw [heq n]
    exact (mem_tateAlgebraEqualRadius_padicComplex_of_radius_le (hradpos r hr) hn (hTmem n i j)).1
  refine ⟨Tn 0, hL, hU, hTall, ⟨0, cU, ?_⟩, ?_, fun n => ?_⟩
  · intro n _ i j
    rw [heq n]
    exact hTg n i j
  · intro σ hσ
    have hT0 : ∀ i j, Tn 0 i j ∈ tateAlgebraEqualRadius ℂ_[p] h ‖cn 0‖ := by
      rw [hcn 0]; exact hTmem 0
    have hP0 : isSenOperatorAtRadius (semilinearSeriesAction₂ p act) (LogarithmicVectorField p N) ‖cn 0‖ H0 (cocyclePadicComplexCoeff U) (Tn 0) := by
      rw [hcn 0]; exact hpinE 0
    exact cocycle_mul_map_senOperator_eq_derivation_add (D 0) ha ha1 hUcoc (eulerDerivation_add N) (eulerDerivation_mul N)
      (fun f hf => eulerDerivation_mem_tateAlgebra N (hc01 0).1 (hc01 0).2 hf) (fun τ hτ f _ => act_senDerivation_comm hL hτ f) hT0 hP0 σ hσ
  · rw [heq n]
    exact hpinE n

end

end AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime
