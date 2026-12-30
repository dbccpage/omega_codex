import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def derivationCoeffSeries (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (i : Fin (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ j, C (c j (Pi.single i 1)) * th j

def senDerivation (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) :
    Derivation ℂ_[p] (padicComplexPowerSeries p (d + 1 + e)) (padicComplexPowerSeries p (d + 1 + e)) :=
  ∑ i, ((1 + X i) * derivationCoeffSeries c th i) • pderiv (R := ℂ_[p]) i

theorem derivation_finset_sum_apply {h : ℕ} {ι : Type*} (s : Finset ι)
    (D : ι → Derivation ℂ_[p] (padicComplexPowerSeries p h) (padicComplexPowerSeries p h)) (f : padicComplexPowerSeries p h) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem senOperatorE_eq_senDerivation (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th f = senDerivation c th f := by
  rw [senDerivation, derivation_finset_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, senDerivation₂, derivationCoeffSeries]

theorem senOperatorE_add (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f + f') = senDerivation₂ p d e c th f + senDerivation₂ p d e c th f' := by
  rw [senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, map_add]

theorem senOperatorE_leibniz (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f * f') = senDerivation₂ p d e c th f * f' + f * senDerivation₂ p d e c th f' := by
  rw [senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem senOperatorE_C (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a : ℂ_[p]) :
    senDerivation₂ p d e c th (C a) = 0 := by
  rw [senOperatorE_eq_senDerivation, show (C a : padicComplexPowerSeries p (d + 1 + e)) = algebraMap ℂ_[p] _ a from rfl,
    Derivation.map_algebraMap]

theorem senOperatorE_C_mul (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a : ℂ_[p])
    (f : padicComplexPowerSeries p (d + 1 + e)) : senDerivation₂ p d e c th (C a * f) = C a * senDerivation₂ p d e c th f := by
  rw [senOperatorE_leibniz, senOperatorE_C, zero_mul, zero_add]

theorem senOperatorE_sum (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) {ι : Type*} (s : Finset ι)
    (f : ι → padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (∑ i ∈ s, f i) = ∑ i ∈ s, senDerivation₂ p d e c th (f i) := by
  rw [senOperatorE_eq_senDerivation, map_sum]
  simp_rw [senOperatorE_eq_senDerivation]

theorem senOperatorE_log (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (k : Fin (d + 1 + e)) :
    senDerivation₂ p d e c th (logOneAddX₂ p k) = derivationCoeffSeries c th k := by
  rw [senDerivation₂, Finset.sum_eq_single k]
  · rw [mul_comm (1 + X k), mul_assoc, one_add_X_mul_pderiv_log_self, mul_one, derivationCoeffSeries]
  · intro i _ hik
    rw [pderiv_log_one_add_X_of_ne k i hik, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem natAdd_ne_castAdd₂ (j : Fin (d + 1)) (l : Fin e) :
    (Fin.natAdd (d + 1) l : Fin (d + 1 + e)) ≠ Fin.castAdd e j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

theorem senOperatorE_logCoordinate_eq_sum (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) (k : Fin (d + 1 + e)) :
    senDerivation₂ p d e c th (invMatrixLogCoordinate c up k) =
      ∑ j, C ((1 : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]) k (Fin.castAdd e j)) *
        invMatrixLogCoordinate c up (Fin.castAdd e j) := by
  rw [invMatrixLogCoordinate, senOperatorE_sum]
  simp_rw [senOperatorE_C_mul, senOperatorE_log, derivationCoeffSeries, th_eq_logCoordinate_castAdd hHT hL,
    ← linearFormMatrix_left (c := c) (up := up), Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← map_sum, ← linearFormMatrixInv_mul hHT, Matrix.mul_apply]

theorem log_senOperatorE_th_and_u (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) :
    (∀ j, senDerivation₂ p d e c th (th j) = th j) ∧ ∀ l, senDerivation₂ p d e c th (u l) = 0 := by
  classical
  refine ⟨fun j => ?_, fun l => ?_⟩
  · conv_lhs => rw [th_eq_logCoordinate_castAdd hHT hL j]
    rw [senOperatorE_logCoordinate_eq_sum hHT hL, th_eq_logCoordinate_castAdd hHT hL j]
    simp [Matrix.one_apply, Fin.castAdd_inj]
  · rw [u_eq_logCoordinate_natAdd hHT hL l, senOperatorE_logCoordinate_eq_sum hHT hL]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.one_apply_ne (natAdd_ne_castAdd₂ j l), map_zero, zero_mul]

theorem polyradiusGaussNorm_sum_le {h : ℕ} {r : ℝ} (hr0 : 0 < r) {ι : Type*} (s : Finset ι)
    (F : ι → padicComplexPowerSeries p h) (hF : ∀ i, F i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    polyradiusGaussNorm (fun _ : Fin h => r) (∑ i ∈ s, F i) ≤
      ∑ i ∈ s, polyradiusGaussNorm (fun _ : Fin h => r) (F i) := by
  classical
  have hnorm := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] h).1 (fun _ => r) (fun _ => hr0)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact le_of_eq ((hnorm.1 0 (zero_mem _)).2.2 rfl)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∑ i ∈ s, F i ∈ tateAlgebraEqualRadius ℂ_[p] h r := sum_mem fun i _ => hF i
    refine (hnorm.2.1 _ (hF a) _ hs).trans ?_
    have h1 := (hnorm.1 _ (hF a)).1
    have h2 := (hnorm.1 _ hs).1
    refine max_le (by linarith) (by linarith)

theorem one_add_X_mem_tateAlgebra {h : ℕ} (r : ℝ) (i : Fin h) :
    (1 + X i : padicComplexPowerSeries p h) ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  refine Subring.add_mem _ (Subring.one_mem _) ?_
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem log_derivationCoeffSeries_mem (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (i : Fin (d + 1 + e)) : derivationCoeffSeries c th i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
  sum_mem fun j _ => mul_mem (isRestricted_C _ _) (by
    rw [th_eq_logCoordinate_castAdd hHT hL j]; exact invMatrixLogCoordinate_mem _ hr0 hr1)

theorem log_senOperatorE_isDerivation_bounded (hHT : isHodgeTateDatum p d e act c up) {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up th u) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r) ∧
    (∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th (f + f') = senDerivation₂ p d e c th f + senDerivation₂ p d e c th f') ∧
    (∀ (a : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th (C a * f) = C a * senDerivation₂ p d e c th f) ∧
    (∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) (senDerivation₂ p d e c th f) ≤
        Cd * polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f) ∧
    (∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
      senDerivation₂ p d e c th (f * f') = senDerivation₂ p d e c th f * f' + f * senDerivation₂ p d e c th f') := by
  have hrh : ∀ _ : Fin (d + 1 + e), (0 : ℝ) < r := fun _ => hr0
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] (d + 1 + e)
  have hnorm := hI0.1 (fun _ => r) hrh
  have hmul := hI0.2.1 (fun _ => r) hrh
  have hA : ∀ i, (1 + X i) * derivationCoeffSeries c th i ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := fun i =>
    mul_mem (one_add_X_mem_tateAlgebra r i) (log_derivationCoeffSeries_mem hHT hL hr0.le hr1 i)
  have hT : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r, ∀ i,
      (1 + X i) * derivationCoeffSeries c th i * pderiv (R := ℂ_[p]) i f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r :=
    fun f hf i => mul_mem (hA i) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.isRestricted_powerSeriesPartialDeriv hrh i hf)
  refine ⟨fun f hf => ?_, fun f _ f' _ => senOperatorE_add th f f',
    fun a f _ => senOperatorE_C_mul th a f, ?_, fun f _ f' _ => senOperatorE_leibniz th f f'⟩
  · rw [senDerivation₂]
    exact sum_mem fun i _ => by simpa [derivationCoeffSeries] using hT f hf i
  · refine ⟨∑ i, polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) ((1 + X i) * derivationCoeffSeries c th i) / r,
      fun f hf => ?_⟩
    have hE : senDerivation₂ p d e c th f = ∑ i, (1 + X i) * derivationCoeffSeries c th i * pderiv (R := ℂ_[p]) i f := by
      simp [senDerivation₂, derivationCoeffSeries]
    rw [hE]
    refine (polyradiusGaussNorm_sum_le hr0 _ _ (hT f hf)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd : pderiv (R := ℂ_[p]) i f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.isRestricted_powerSeriesPartialDeriv hrh i hf
    rw [hmul _ (hA i) _ hd]
    have h1 := (hnorm.1 _ (hA i)).1
    have h2 : polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) (pderiv (R := ℂ_[p]) i f) ≤
        polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f / r := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_powerSeriesPartialDeriv_le hrh i hf
    calc polyradiusGaussNorm (fun _ => r) ((1 + X i) * derivationCoeffSeries c th i) *
          polyradiusGaussNorm (fun _ => r) (pderiv (R := ℂ_[p]) i f)
        ≤ polyradiusGaussNorm (fun _ => r) ((1 + X i) * derivationCoeffSeries c th i) *
          (polyradiusGaussNorm (fun _ => r) f / r) := mul_le_mul_of_nonneg_left h2 h1
      _ = _ := by ring

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
