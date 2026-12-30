import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmUniqueness

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def variableActionSeries {h : ℕ} (act' : OpenInertiaAction p h) (σ : padicInertiaSubgroup p)
    (i : Fin h) : padicComplexPowerSeries p h :=
  MvPowerSeries.map (rankOneBaseCp p).ι (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (openActionMatrixEntry p act') σ i)

theorem variableActionSeries_const {h : ℕ} (act' : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (i : Fin h) : constantCoeff (variableActionSeries act' σ i) = 0 :=
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.PzC_const _ _ σ i

theorem variableActionSeries_hasSubst {h : ℕ} (act' : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) : HasSubst (variableActionSeries act' σ) :=
  hasSubst_of_constantCoeff_zero (variableActionSeries_const act' σ)

def powerSeriesActionRingHom {h : ℕ} (act' : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) :
    padicComplexPowerSeries p h →+* padicComplexPowerSeries p h :=
  (substAlgHom (variableActionSeries_hasSubst act' σ)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ))

theorem action_eq_powerSeriesActionRingHom {h : ℕ} (act' : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) : semilinearSeriesAction₂ p act' σ f = powerSeriesActionRingHom act' σ f := by
  rw [powerSeriesActionRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]
  rfl

theorem powerSeriesActionRingHom_C {h : ℕ} (act' : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (a : ℂ_[p]) : powerSeriesActionRingHom act' σ (C a) = C (σ • a) := by
  rw [powerSeriesActionRingHom, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom, subst_C]
  rfl

theorem one_add_X_mul_pderiv_action_X₂ {h : ℕ} (act' : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (i m : Fin h) :
    (1 + X m) * pderiv (R := ℂ_[p]) m (variableActionSeries act' σ i) =
      C ((rankOneBaseCp p).ι (openActionMatrixEntry p act' σ i m)) * (1 + variableActionSeries act' σ i) := by
  have h1 := congrArg (MvPowerSeries.map (rankOneBaseCp p).ι)
    (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) (fun j => openActionMatrixEntry p act' σ i j) m)
  rw [map_mul, map_mul, map_add, map_one, map_X, map_C, ← pderiv_map_padicInt_series] at h1
  have h2 : 1 + variableActionSeries act' σ i =
      MvPowerSeries.map (rankOneBaseCp p).ι (∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act' σ i j)) := by
    show 1 + MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act' σ i j)) - 1) = _
    rw [map_sub, map_one]
    ring
  have h3 : pderiv (R := ℂ_[p]) m (variableActionSeries act' σ i) =
      pderiv (R := ℂ_[p]) m (MvPowerSeries.map (rankOneBaseCp p).ι (∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act' σ i j))) := by
    rw [← h2, map_add, Derivation.map_one_eq_zero, zero_add]
  rw [h3, h1, h2]

theorem action_log_one_add_X_eq_sum {h : ℕ} (act' : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (i : Fin h) :
    semilinearSeriesAction₂ p act' σ (logOneAddX₂ p i) =
      ∑ k, C ((rankOneBaseCp p).ι (openActionMatrixEntry p act' σ i k)) * logOneAddX₂ p k := by
  set φ := variableActionSeries act' σ with hφ
  have hq : HasSubst (fun _ : Fin 1 => φ i) :=
    hasSubst_of_constantCoeff_zero fun _ => variableActionSeries_const act' σ i
  have hXi : HasSubst (fun _ : Fin 1 => (X i : padicComplexPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i
  have h1 : semilinearSeriesAction₂ p act' σ (logOneAddX₂ p i) = subst (fun _ : Fin 1 => φ i) (mulFormalLog (Cp := ℂ_[p])) := by
    rw [action_eq_powerSeriesActionRingHom, powerSeriesActionRingHom, RingHom.comp_apply, map_inertia_log_one_add_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, log_eq_renameToVariable_mulFormalLog, renameToVariable,
      rename_eq_subst, subst_comp_subst_apply _ (variableActionSeries_hasSubst act' σ)]
    · congr 1
      funext s
      show subst _ (X i) = _
      rw [subst_X (variableActionSeries_hasSubst act' σ)]
    · exact hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  rw [h1]
  have hinv : subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
      (1 + φ i) = 1 := by
    have hh := mulInvariantDerivation_log (Cp := ℂ_[p])
    rw [mulInvariantDerivation_apply] at hh
    have h2 := congrArg (subst (fun _ : Fin 1 => φ i)) hh
    have h3 : subst (fun _ : Fin 1 => φ i) (1 : MvPowerSeries (Fin 1) ℂ_[p]) = 1 := by
      rw [← coe_substAlgHom hq, map_one]
    rw [subst_mul hq, subst_add hq, subst_X hq, h3] at h2
    rw [mul_comm]
    exact h2
  apply sub_eq_zero.mp
  refine AbsoluteGrothendieck.MultivariableSenOperator.Leaf.eq_of_constantCoeff_eq_of_invariant_deriv_eq (c := fun _ : Fin h => (0 : ℂ_[p])) (H := 0) ?_ ?_ ?_
  · rw [map_sub, AbsoluteGrothendieck.MultivariableSenOperator.Leaf.constantCoeff_subst_of_constantCoeff_eq_zero hq (fun _ => variableActionSeries_const act' σ i),
      mulFormalLog_const, map_sum, map_zero]
    simp [log_eq_renameToVariable_mulFormalLog, renameToVariable_const, mulFormalLog_const]
  · intro m
    rw [map_sub, mul_sub, map_sum, Finset.mul_sum]
    rw [AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain hq (fun _ => variableActionSeries_const act' σ i), Fin.sum_univ_one]
    have hB : ∀ k, (1 + X m) * pderiv (R := ℂ_[p]) m
        (C ((rankOneBaseCp p).ι (openActionMatrixEntry p act' σ i k)) * logOneAddX₂ p k) =
        C ((rankOneBaseCp p).ι (openActionMatrixEntry p act' σ i k)) * (if m = k then 1 else 0) := by
      intro k
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
        mul_left_comm]
      split_ifs with hmk
      · subst hmk; rw [one_add_X_mul_pderiv_log_self]
      · rw [pderiv_log_one_add_X_of_ne k m hmk, mul_zero]
    simp_rw [hB, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [show (1 + X m) * (subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
        pderiv (R := ℂ_[p]) m (φ i)) =
        subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
          ((1 + X m) * pderiv (R := ℂ_[p]) m (φ i)) by ring, hφ, one_add_X_mul_pderiv_action_X₂, ← hφ]
    rw [show subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
        (C ((rankOneBaseCp p).ι (openActionMatrixEntry p act' σ i m)) * (1 + φ i)) =
        C ((rankOneBaseCp p).ι (openActionMatrixEntry p act' σ i m)) *
          (subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) * (1 + φ i))
        by ring, hinv]
    simp
  · intro m
    simp

theorem appendedLinearForms_action (hHT : openActionHodgeTateData p d e act c up) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (k : Fin (d + 1 + e))
    (a : padicRationalSpace p (d + 1 + e)) :
    appendedLinearForms c up k (act σ a) = cyclotomicEigenvalue d e σ k * σ • appendedLinearForms c up k a := by
  induction k using Fin.addCases with
  | left j => simpa [appendedLinearForms, cyclotomicEigenvalue] using hHT.2.2.2.2.2.1 σ hσ j a
  | right l => simpa [appendedLinearForms, cyclotomicEigenvalue] using hHT.2.2.2.2.2.2.1 σ hσ l a

theorem sum_actionMatrix_mul_linearFormMatrix (hHT : openActionHodgeTateData p d e act c up) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (i k : Fin (d + 1 + e)) :
    ∑ k', (rankOneBaseCp p).ι (openActionMatrixEntry p act σ i k') * linearFormMatrix c up k' k =
      cyclotomicEigenvalue d e σ k * σ • linearFormMatrix c up i k := by
  have h1 := AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (appendedLinearForms c up k) (continuous_appendedLinearForms hHT k)
    (act σ (Pi.single i 1))
  rw [appendedLinearForms_action hHT σ hσ] at h1
  simp only [linearFormMatrix]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  show algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom (openActionMatrixEntry p act σ i j)) = _
  rw [inertiaCongruenceLevelSet_mat_coe hHT.1]

def actionMatrixPadicComplex {h : ℕ} (act' : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) :
    Matrix (Fin h) (Fin h) ℂ_[p] :=
  Matrix.of fun i k' => (rankOneBaseCp p).ι (openActionMatrixEntry p act' σ i k')

theorem lg_N_key (hHT : openActionHodgeTateData p d e act c up) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) :
    (linearFormMatrixInv c up).map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) * actionMatrixPadicComplex act σ =
      Matrix.diagonal (cyclotomicEigenvalue d e σ) * linearFormMatrixInv c up := by
  set f := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hf
  set M := linearFormMatrix c up with hMdef
  set N := linearFormMatrixInv c up with hNdef
  set A := actionMatrixPadicComplex act σ with hAdef
  set D := Matrix.diagonal (cyclotomicEigenvalue d e σ) with hD
  have hMN : M * N = 1 := linearFormMatrix_mul_linearFormMatrixInv hHT
  have hNM : N * M = 1 := linearFormMatrixInv_mul_linearFormMatrix hHT
  have hNMσ : N.map f * M.map f = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one f (map_zero f) (map_one f)]
  have hA : A * M = M.map f * D := by
    ext i k
    rw [hD, Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hAdef, actionMatrixPadicComplex, Matrix.of_apply, Matrix.map_apply]
    rw [sum_actionMatrix_mul_linearFormMatrix hHT σ hσ i k, hf]
    rw [mul_comm]
    rfl
  calc N.map f * A = N.map f * A * (M * N) := by rw [hMN, Matrix.mul_one]
    _ = N.map f * (A * M) * N := by simp only [Matrix.mul_assoc]
    _ = (N.map f * M.map f) * D * N := by rw [hA]; simp only [Matrix.mul_assoc]
    _ = D * N := by rw [hNMσ, Matrix.one_mul]

theorem action_logCoordinate_eq_eigenvalue_mul₂ (hHT : openActionHodgeTateData p d e act c up) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (k : Fin (d + 1 + e)) :
    semilinearSeriesAction₂ p act σ (invMatrixLogCoordinate c up k) = C (cyclotomicEigenvalue d e σ k) * invMatrixLogCoordinate c up k := by
  have e1 : ∀ i, powerSeriesActionRingHom act σ (C (linearFormMatrixInv c up k i) * logOneAddX₂ p i) =
      C ((linearFormMatrixInv c up).map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) k i) *
        ∑ k', C (actionMatrixPadicComplex act σ i k') * logOneAddX₂ p k' := by
    intro i
    rw [map_mul, powerSeriesActionRingHom_C, ← action_eq_powerSeriesActionRingHom, action_log_one_add_X_eq_sum]
    rfl
  rw [action_eq_powerSeriesActionRingHom, invMatrixLogCoordinate, map_sum, Finset.sum_congr rfl fun i _ => e1 i,
    sum_C_mul_sum_C_mul, lg_N_key hHT σ hσ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Matrix.diagonal_mul, map_mul, mul_assoc]

theorem log_action_th_eq_chi_mul_and_action_u_eq (hHT : openActionHodgeTateData p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (σ : padicInertiaSubgroup p)
    (hσ : σ ∈ act.G) :
    (∀ j, semilinearSeriesAction₂ p act σ (th j) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * th j) ∧
      ∀ l, semilinearSeriesAction₂ p act σ (u l) = u l := by
  refine ⟨fun j => ?_, fun l => ?_⟩
  · rw [th_eq_logCoordinate_castAdd₂ hHT hL, action_logCoordinate_eq_eigenvalue_mul₂ hHT σ hσ]
    simp [cyclotomicEigenvalue]
  · rw [u_eq_logCoordinate_natAdd₂ hHT hL, action_logCoordinate_eq_eigenvalue_mul₂ hHT σ hσ]
    simp [cyclotomicEigenvalue]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
