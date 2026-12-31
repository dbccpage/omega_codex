import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.DerivationBound

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

def appendedLinearForms (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) :
    Fin (d + 1 + e) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]) :=
  Fin.append c up

def linearFormMatrix (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) :
    Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p] :=
  fun i k => appendedLinearForms c up k (Pi.single i 1)

def linearFormMatrixInv (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) :
    Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p] :=
  (linearFormMatrix c up)⁻¹

def invMatrixLogCoordinate (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (k : Fin (d + 1 + e)) :
    padicComplexPowerSeries p (d + 1 + e) :=
  ∑ i, C (linearFormMatrixInv c up k i) * logOneAddX₂ p i

variable {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem linearFormMatrix_left (i : Fin (d + 1 + e)) (j : Fin (d + 1)) :
    linearFormMatrix c up i (Fin.castAdd e j) = c j (Pi.single i 1) := by
  simp [linearFormMatrix, appendedLinearForms]

theorem linearFormMatrix_right (i : Fin (d + 1 + e)) (l : Fin e) :
    linearFormMatrix c up i (Fin.natAdd (d + 1) l) = up l (Pi.single i 1) := by
  simp [linearFormMatrix, appendedLinearForms]

theorem logIdentity_iff_linearFormMatrix (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (u : Fin e → padicComplexPowerSeries p (d + 1 + e)) :
    isLogHodgeTateDecomposition p d e c up th u ↔
      ∀ i, logOneAddX₂ p i = ∑ k, C (linearFormMatrix c up i k) * Fin.append th u k := by
  refine forall_congr' fun i => ?_
  conv_rhs => rhs; rw [Fin.sum_univ_add]
  simp only [linearFormMatrix, appendedLinearForms, Fin.append_left, Fin.append_right]

theorem appendedLinearForms_cont (hHT : isHodgeTateDatum p d e act c up) (k : Fin (d + 1 + e)) :
    Continuous (appendedLinearForms c up k) := by
  induction k using Fin.addCases with
  | left j => simpa [appendedLinearForms] using hHT.2.2.1 j
  | right l => simpa [appendedLinearForms] using hHT.2.2.2.1 l

theorem linearFormMatrix_unit (hHT : isHodgeTateDatum p d e act c up) : IsUnit (linearFormMatrix c up).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hdet
  apply hv0
  have hall : ∀ a, ∑ k, v k * appendedLinearForms c up k a = 0 := by
    intro a
    simp_rw [fun k => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (appendedLinearForms c up k) (appendedLinearForms_cont hHT k) a,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, linearFormMatrix, Pi.zero_apply] at this
    calc ∑ k, v k * (algebraMap ℚ_[p] ℂ_[p] (a i) * appendedLinearForms c up k (Pi.single i 1))
        = algebraMap ℚ_[p] ℂ_[p] (a i) * ∑ k, appendedLinearForms c up k (Pi.single i 1) * v k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = 0 := by rw [this, mul_zero]
  have hsplit : ∀ a, ∑ j, v (Fin.castAdd e j) * c j a + ∑ l, v (Fin.natAdd (d + 1) l) * up l a = 0 := by
    intro a
    have := hall a
    rw [Fin.sum_univ_add] at this
    simpa [appendedLinearForms] using this
  obtain ⟨h0, hu⟩ := hHT.2.2.2.2.2.2.2 _ _ hsplit
  funext k
  induction k using Fin.addCases with
  | left j => exact congrFun h0 j
  | right l => exact congrFun hu l

theorem linearFormMatrixInv_mul (hHT : isHodgeTateDatum p d e act c up) : linearFormMatrixInv c up * linearFormMatrix c up = 1 :=
  Matrix.nonsing_inv_mul _ (linearFormMatrix_unit hHT)

theorem linearFormMatrix_mul_inv (hHT : isHodgeTateDatum p d e act c up) : linearFormMatrix c up * linearFormMatrixInv c up = 1 :=
  Matrix.mul_nonsing_inv _ (linearFormMatrix_unit hHT)

theorem sum_C_mul_sum_C_mul {h : ℕ} (A B : Matrix (Fin h) (Fin h) ℂ_[p]) (f : Fin h → padicComplexPowerSeries p h)
    (i : Fin h) :
    ∑ k, C (A i k) * ∑ m, C (B k m) * f m = ∑ m, C ((A * B) i m) * f m := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum, Finset.sum_mul]

theorem sum_C_one_mul {h : ℕ} (f : Fin h → padicComplexPowerSeries p h) (i : Fin h) :
    ∑ m, C ((1 : Matrix (Fin h) (Fin h) ℂ_[p]) i m) * f m = f i := by
  classical
  simp [Matrix.one_apply]

theorem invMatrixLogCoordinate_logId (hHT : isHodgeTateDatum p d e act c up) :
    isLogHodgeTateDecomposition p d e c up (fun j => invMatrixLogCoordinate c up (Fin.castAdd e j))
      (fun l => invMatrixLogCoordinate c up (Fin.natAdd (d + 1) l)) := by
  rw [logIdentity_iff_linearFormMatrix, Fin.append_castAdd_natAdd]
  intro i
  simp only [invMatrixLogCoordinate]
  rw [sum_C_mul_sum_C_mul, linearFormMatrix_mul_inv hHT, sum_C_one_mul]

theorem append_eq_logCoordinate (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (k : Fin (d + 1 + e)) :
    Fin.append th u k = invMatrixLogCoordinate c up k := by
  rw [logIdentity_iff_linearFormMatrix] at hL
  simp only [invMatrixLogCoordinate]
  simp_rw [hL]
  rw [sum_C_mul_sum_C_mul, linearFormMatrixInv_mul hHT, sum_C_one_mul]

theorem th_eq_logCoordinate_castAdd (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (j : Fin (d + 1)) :
    th j = invMatrixLogCoordinate c up (Fin.castAdd e j) := by
  rw [← append_eq_logCoordinate hHT hL, Fin.append_left]

theorem u_eq_logCoordinate_natAdd (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (l : Fin e) :
    u l = invMatrixLogCoordinate c up (Fin.natAdd (d + 1) l) := by
  rw [← append_eq_logCoordinate hHT hL, Fin.append_right]

def finOneEmbedding {h : ℕ} (i : Fin h) : Fin 1 ↪ Fin h := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

def renameToVariable {h : ℕ} (i : Fin h) : MvPowerSeries (Fin 1) ℂ_[p] →ₐ[ℂ_[p]] padicComplexPowerSeries p h :=
  rename (finOneEmbedding i)

theorem renameToVariable_X {h : ℕ} (i : Fin h) (s : Fin 1) : renameToVariable (p := p) i (X s) = X i := by
  rw [renameToVariable, rename_X]; rfl

theorem renameToVariable_const {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    constantCoeff (renameToVariable i f) = constantCoeff f := by
  rw [renameToVariable, constantCoeff_rename]

theorem coeff_renameToVariable {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin 1) ℂ_[p]) (J : Fin h →₀ ℕ) :
    coeff J (renameToVariable i f) =
      if J = Finsupp.single i (J i) then coeff (Finsupp.single 0 (J i)) f else 0 := by
  classical
  split_ifs with hJ
  · conv_lhs => rw [hJ]
    rw [show Finsupp.single i (J i) =
        Finsupp.embDomain (finOneEmbedding i) (Finsupp.single 0 (J i)) by
      rw [Finsupp.embDomain_single]; rfl]
    rw [renameToVariable, coeff_embDomain_rename]
  · rw [renameToVariable, coeff_rename_eq_zero]
    rintro ⟨x, hx⟩
    apply hJ
    rw [← hx, ← Finsupp.embDomain_eq_mapDomain]
    have hx0 : x = Finsupp.single 0 (x 0) :=
      Finsupp.ext fun s => by rw [Subsingleton.elim s 0]; simp
    rw [hx0, Finsupp.embDomain_single]
    show Finsupp.single i (x 0) = Finsupp.single i ((Finsupp.single i (x 0)) i)
    simp

theorem pderiv_renameToVariable_of_ne {h : ℕ} (i k : Fin h) (hki : k ≠ i) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    pderiv (R := ℂ_[p]) k (renameToVariable i f) = 0 := by
  classical
  ext J
  rw [coeff_pderiv, coeff_renameToVariable, map_zero]
  rw [if_neg, zero_mul]
  intro h
  have := congrArg (fun J => J k) h
  simp [hki.symm] at this

theorem pderiv_renameToVariable_self {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    pderiv (R := ℂ_[p]) i (renameToVariable i f) = renameToVariable i (pderiv (R := ℂ_[p]) 0 f) := by
  classical
  ext J
  rw [coeff_pderiv, coeff_renameToVariable, coeff_renameToVariable, coeff_pderiv]
  by_cases hJ : J = Finsupp.single i (J i)
  · rw [if_pos, if_pos hJ]
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_add]
    · conv_lhs => rw [hJ]
      simp [Finsupp.single_add]
  · rw [if_neg, if_neg hJ, zero_mul]
    intro h
    apply hJ
    ext k
    have := congrArg (fun J => J k) h
    by_cases hk : k = i
    · subst hk; simp
    · simpa [Finsupp.single_apply, Ne.symm hk] using this

theorem renameToVariable_restricted {h : ℕ} (i : Fin h) (r : ℝ) (f : MvPowerSeries (Fin 1) ℂ_[p])
    (hf : IsRestricted (fun _ : Fin 1 => r) f) :
    IsRestricted (fun _ : Fin h => r) (renameToVariable i f) := by
  classical
  rw [IsRestricted, Metric.tendsto_nhds] at *
  intro ε hε
  have h1 := hf ε hε
  rw [Filter.eventually_cofinite] at h1 ⊢
  refine (h1.image (fun t => Finsupp.single i (t 0))).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  by_cases hJ : t = Finsupp.single i (t i)
  · refine ⟨Finsupp.single 0 (t i), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [coeff_renameToVariable, if_pos hJ] at ht
      have hprod : t.prod (fun _ e => r ^ e) = (Finsupp.single (0 : Fin 1) (t i)).prod
          (fun _ e => r ^ e) := by
        conv_lhs => rw [hJ]
        rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
      rw [hprod] at ht
      exact ht
    · simp only
      rw [Finsupp.single_eq_same]
      exact hJ.symm
  · exfalso
    apply ht
    rw [coeff_renameToVariable, if_neg hJ, norm_zero, zero_mul, dist_self]
    exact hε

theorem log_eq_renameToVariable_mulFormalLog {h : ℕ} (i : Fin h) :
    logOneAddX₂ p i = renameToVariable i (mulFormalLog (Cp := ℂ_[p])) := by
  ext J
  rw [coeff_renameToVariable, mulFormalLog_coeff_single]
  show (if J = Finsupp.single i (J i) ∧ 0 < J i then _ else _) = _
  by_cases hJ : J = Finsupp.single i (J i)
  · rw [if_pos hJ]
    by_cases h0 : J i = 0
    · rw [if_neg (by omega), if_pos h0]
    · rw [if_pos ⟨hJ, Nat.pos_of_ne_zero h0⟩, if_neg h0]
  · rw [if_neg (fun h' => hJ h'.1), if_neg hJ]

theorem log_one_add_X_mem_tateAlgebra {h : ℕ} (i : Fin h) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    logOneAddX₂ p i ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  rw [log_eq_renameToVariable_mulFormalLog]
  exact renameToVariable_restricted i r _ (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.lb_log_mem hr0 hr1)

theorem invMatrixLogCoordinate_mem (k : Fin (d + 1 + e)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    invMatrixLogCoordinate c up k ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
  sum_mem fun i _ => mul_mem (isRestricted_C _ _) (log_one_add_X_mem_tateAlgebra i hr0 hr1)

theorem coeff_single_log_one_add_X {h : ℕ} (i j : Fin h) :
    coeff (Finsupp.single j 1) (logOneAddX₂ p i) = if i = j then 1 else 0 := by
  classical
  rw [log_eq_renameToVariable_mulFormalLog, coeff_renameToVariable]
  by_cases hij : i = j
  · subst hij
    rw [if_pos (by simp), if_pos rfl, Finsupp.single_eq_same]
    exact mulFormalLog_lin
  · rw [if_neg, if_neg hij]
    intro h'
    have := congrArg (fun J => J j) h'
    simp [hij] at this

theorem coeff_single_logCoordinate (k j : Fin (d + 1 + e)) :
    coeff (Finsupp.single j 1) (invMatrixLogCoordinate c up k) = linearFormMatrixInv c up k j := by
  classical
  rw [invMatrixLogCoordinate, map_sum]
  simp_rw [coeff_C_mul, coeff_single_log_one_add_X]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem one_add_X_mul_pderiv_log_self {h : ℕ} (i : Fin h) :
    (1 + X i) * pderiv (R := ℂ_[p]) i (logOneAddX₂ p i) = 1 := by
  have h1 := mulInvariantDerivation_log (Cp := ℂ_[p])
  rw [mulInvariantDerivation_apply] at h1
  have h2 := congrArg (renameToVariable (p := p) i) h1
  rw [map_mul, map_add, map_one, renameToVariable_X] at h2
  rw [log_eq_renameToVariable_mulFormalLog, pderiv_renameToVariable_self]
  exact h2

theorem pderiv_log_one_add_X_of_ne {h : ℕ} (i k : Fin h) (hki : k ≠ i) :
    pderiv (R := ℂ_[p]) k (logOneAddX₂ p i) = 0 := by
  rw [log_eq_renameToVariable_mulFormalLog]
  exact pderiv_renameToVariable_of_ne i k hki _

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
