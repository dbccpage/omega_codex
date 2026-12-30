import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.LogBinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.InvariantDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def actionOnVariable {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (i : Fin h) : padicComplexPowerSeries p h :=
  MvPowerSeries.map (rankOneBaseCp p).ι (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries p (latticeActionMatrixEntry p act') σ i)

theorem actionOnVariable_const {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (i : Fin h) : constantCoeff (actionOnVariable act' σ i) = 0 :=
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.PzC_const _ _ σ i

theorem actionOnVariable_hasSubst {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) : HasSubst (actionOnVariable act' σ) :=
  hasSubst_of_constantCoeff_zero (actionOnVariable_const act' σ)

def seriesActionRingHom₂ {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p) :
    padicComplexPowerSeries p h →+* padicComplexPowerSeries p h :=
  (substAlgHom (actionOnVariable_hasSubst act' σ)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ))

theorem action_eq_seriesActionRingHom {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) : inertiaPowerSeriesAction p act' σ f = seriesActionRingHom₂ act' σ f := by
  rw [seriesActionRingHom₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]
  rfl

theorem seriesActionRingHom₂_C {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (a : ℂ_[p]) : seriesActionRingHom₂ act' σ (C a) = C (σ • a) := by
  rw [seriesActionRingHom₂, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom, subst_C]
  rfl

theorem map_inertia_log_one_add_X {h : ℕ} (σ : padicInertiaSubgroup p) (i : Fin h) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (logOneAddX₂ p i) =
      logOneAddX₂ p i := by
  ext I
  rw [coeff_map]
  show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (logOneAddX₂ p i I) = logOneAddX₂ p i I
  unfold logOneAddX₂
  split_ifs <;> simp [map_div₀]

theorem pderiv_map_padicInt_series {h : ℕ} (φ : ℤ_[p] →+* ℂ_[p]) (m : Fin h) (f : padicIntMvPowerSeries p h) :
    pderiv (R := ℂ_[p]) m (MvPowerSeries.map φ f) = MvPowerSeries.map φ (pderiv (R := ℤ_[p]) m f) := by
  ext J
  rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul]
  congr 1
  simp

theorem one_add_X_mul_pderiv_action_X {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (i m : Fin h) :
    (1 + X m) * pderiv (R := ℂ_[p]) m (actionOnVariable act' σ i) =
      C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act' σ i m)) * (1 + actionOnVariable act' σ i) := by
  have h1 := congrArg (MvPowerSeries.map (rankOneBaseCp p).ι)
    (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) (fun j => latticeActionMatrixEntry p act' σ i j) m)
  rw [map_mul, map_mul, map_add, map_one, map_X, map_C, ← pderiv_map_padicInt_series] at h1
  have h2 : 1 + actionOnVariable act' σ i =
      MvPowerSeries.map (rankOneBaseCp p).ι (∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act' σ i j)) := by
    show 1 + MvPowerSeries.map (rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act' σ i j)) - 1) = _
    rw [map_sub, map_one]
    ring
  have h3 : pderiv (R := ℂ_[p]) m (actionOnVariable act' σ i) =
      pderiv (R := ℂ_[p]) m (MvPowerSeries.map (rankOneBaseCp p).ι (∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act' σ i j))) := by
    rw [← h2, map_add, Derivation.map_one_eq_zero, zero_add]
  rw [h3, h1, h2]

theorem action_log_one_add_X {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (i : Fin h) :
    inertiaPowerSeriesAction p act' σ (logOneAddX₂ p i) =
      ∑ k, C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act' σ i k)) * logOneAddX₂ p k := by
  set φ := actionOnVariable act' σ with hφ
  have hq : HasSubst (fun _ : Fin 1 => φ i) :=
    hasSubst_of_constantCoeff_zero fun _ => actionOnVariable_const act' σ i
  have hXi : HasSubst (fun _ : Fin 1 => (X i : padicComplexPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i
  have h1 : inertiaPowerSeriesAction p act' σ (logOneAddX₂ p i) = subst (fun _ : Fin 1 => φ i) (mulFormalLog (Cp := ℂ_[p])) := by
    rw [action_eq_seriesActionRingHom, seriesActionRingHom₂, RingHom.comp_apply, map_inertia_log_one_add_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, log_eq_renameToVariable_mulFormalLog, renameToVariable,
      rename_eq_subst, subst_comp_subst_apply _ (actionOnVariable_hasSubst act' σ)]
    · congr 1
      funext s
      show subst _ (X i) = _
      rw [subst_X (actionOnVariable_hasSubst act' σ)]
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
  · rw [map_sub, AbsoluteGrothendieck.MultivariableSenOperator.Leaf.constantCoeff_subst_of_constantCoeff_eq_zero hq (fun _ => actionOnVariable_const act' σ i),
      mulFormalLog_const, map_sum, map_zero]
    simp [log_eq_renameToVariable_mulFormalLog, renameToVariable_const, mulFormalLog_const]
  · intro m
    rw [map_sub, mul_sub, map_sum, Finset.mul_sum]
    rw [AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain hq (fun _ => actionOnVariable_const act' σ i), Fin.sum_univ_one]
    have hB : ∀ k, (1 + X m) * pderiv (R := ℂ_[p]) m
        (C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act' σ i k)) * logOneAddX₂ p k) =
        C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act' σ i k)) * (if m = k then 1 else 0) := by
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
          ((1 + X m) * pderiv (R := ℂ_[p]) m (φ i)) by ring, hφ, one_add_X_mul_pderiv_action_X, ← hφ]
    rw [show subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
        (C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act' σ i m)) * (1 + φ i)) =
        C ((rankOneBaseCp p).ι (latticeActionMatrixEntry p act' σ i m)) *
          (subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) * (1 + φ i))
        by ring, hinv]
    simp
  · intro m
    simp

def cyclotomicEigenvalue (d e : ℕ) (σ : padicInertiaSubgroup p) : Fin (d + 1 + e) → ℂ_[p] :=
  Fin.append (fun _ : Fin (d + 1) => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) (fun _ : Fin e => 1)

theorem appendedLinearForms_act (hHT : isHodgeTateDatum p d e act c up) (σ : padicInertiaSubgroup p) (k : Fin (d + 1 + e))
    (a : padicRationalSpace p (d + 1 + e)) :
    appendedLinearForms c up k (act σ a) = cyclotomicEigenvalue d e σ k * σ • appendedLinearForms c up k a := by
  induction k using Fin.addCases with
  | left j => simpa [appendedLinearForms, cyclotomicEigenvalue] using hHT.2.2.2.2.2.1 σ j a
  | right l => simpa [appendedLinearForms, cyclotomicEigenvalue] using hHT.2.2.2.2.2.2.1 σ l a

theorem linearFormMatrix_act (hHT : isHodgeTateDatum p d e act c up) (σ : padicInertiaSubgroup p) (i k : Fin (d + 1 + e)) :
    ∑ k', (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ i k') * linearFormMatrix c up k' k =
      cyclotomicEigenvalue d e σ k * σ • linearFormMatrix c up i k := by
  have h1 := AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (appendedLinearForms c up k) (appendedLinearForms_cont hHT k)
    (act σ (Pi.single i 1))
  rw [appendedLinearForms_act hHT] at h1
  simp only [linearFormMatrix]
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  show algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom (latticeActionMatrixEntry p act σ i j)) = _
  rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.congruenceLevelSet_mat_coe hHT.1]

def actionExponentMatrix {h : ℕ} (act' : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p) :
    Matrix (Fin h) (Fin h) ℂ_[p] :=
  Matrix.of fun i k' => (rankOneBaseCp p).ι (latticeActionMatrixEntry p act' σ i k')

theorem linearFormMatrixInv_key (hHT : isHodgeTateDatum p d e act c up) (σ : padicInertiaSubgroup p) :
    (linearFormMatrixInv c up).map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) * actionExponentMatrix act σ =
      Matrix.diagonal (cyclotomicEigenvalue d e σ) * linearFormMatrixInv c up := by
  set f := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hf
  set M := linearFormMatrix c up with hMdef
  set N := linearFormMatrixInv c up with hNdef
  set A := actionExponentMatrix act σ with hAdef
  set D := Matrix.diagonal (cyclotomicEigenvalue d e σ) with hD
  have hMN : M * N = 1 := linearFormMatrix_mul_inv hHT
  have hNM : N * M = 1 := linearFormMatrixInv_mul hHT
  have hNMσ : N.map f * M.map f = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one f (map_zero f) (map_one f)]
  have hA : A * M = M.map f * D := by
    ext i k
    rw [hD, Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hAdef, actionExponentMatrix, Matrix.of_apply, Matrix.map_apply]
    rw [linearFormMatrix_act hHT σ i k, hf]
    rw [mul_comm]
    rfl
  calc N.map f * A = N.map f * A * (M * N) := by rw [hMN, Matrix.mul_one]
    _ = N.map f * (A * M) * N := by simp only [Matrix.mul_assoc]
    _ = (N.map f * M.map f) * D * N := by rw [hA]; simp only [Matrix.mul_assoc]
    _ = D * N := by rw [hNMσ, Matrix.one_mul]

theorem action_logCoordinate_eq_eigenvalue_mul (hHT : isHodgeTateDatum p d e act c up) (σ : padicInertiaSubgroup p) (k : Fin (d + 1 + e)) :
    inertiaPowerSeriesAction p act σ (invMatrixLogCoordinate c up k) = C (cyclotomicEigenvalue d e σ k) * invMatrixLogCoordinate c up k := by
  have e1 : ∀ i, seriesActionRingHom₂ act σ (C (linearFormMatrixInv c up k i) * logOneAddX₂ p i) =
      C ((linearFormMatrixInv c up).map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) k i) *
        ∑ k', C (actionExponentMatrix act σ i k') * logOneAddX₂ p k' := by
    intro i
    rw [map_mul, seriesActionRingHom₂_C, ← action_eq_seriesActionRingHom, action_log_one_add_X]
    rfl
  rw [action_eq_seriesActionRingHom, invMatrixLogCoordinate, map_sum, Finset.sum_congr rfl fun i _ => e1 i,
    sum_C_mul_sum_C_mul, linearFormMatrixInv_key hHT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Matrix.diagonal_mul, map_mul, mul_assoc]

theorem log_action_th_and_u (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (σ : padicInertiaSubgroup p) :
    (∀ j, inertiaPowerSeriesAction p act σ (th j) = C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ)) * th j) ∧
      ∀ l, inertiaPowerSeriesAction p act σ (u l) = u l := by
  refine ⟨fun j => ?_, fun l => ?_⟩
  · rw [th_eq_logCoordinate_castAdd hHT hL, action_logCoordinate_eq_eigenvalue_mul hHT]
    simp [cyclotomicEigenvalue]
  · rw [u_eq_logCoordinate_natAdd hHT hL, action_logCoordinate_eq_eigenvalue_mul hHT]
    simp [cyclotomicEigenvalue]

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
