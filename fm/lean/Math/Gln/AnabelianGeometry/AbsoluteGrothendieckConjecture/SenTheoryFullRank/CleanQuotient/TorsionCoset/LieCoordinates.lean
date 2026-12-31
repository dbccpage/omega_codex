import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.EulerOperator

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}
    (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    {dA eA : ℕ} {actA : padicInertiaSubgroup p →* (padicRationalSpace p (dA + 1 + eA) ≃ₗ[ℚ_[p]] padicRationalSpace p (dA + 1 + eA))}
    {cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])}
    {upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p])}
    {q : padicRationalSpace p (dA + 1 + eA) →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin (dA + 1 + eA) → ℂ_[p]}

theorem mvPowerSeries_pderiv_C_mul {g : ℕ} (k : Fin g) (a : Cp) (F : MvPowerSeries (Fin g) Cp) :
    pderiv (R := Cp) k (C a * F) = C a * pderiv (R := Cp) k F := by
  rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]

def quotientWeights (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (cA : Fin (dA + 1) → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p]))
    (upA : Fin eA → (padicRationalSpace p (dA + 1 + eA) →+ ℂ_[p]))
    (q : padicRationalSpace p (dA + 1 + eA) →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (lam : Fin (dA + 1) → Cp)
    (mu : Fin eA → Fin S.e → Cp) : Prop :=
  (∀ i, S.be (quotientBasisImage O q i) = ∑ j, O.io (cA j (Pi.single i 1)) * lam j) ∧
    ∀ i l, S.up l (quotientBasisImage O q i) = ∑ k, O.io (upA k (Pi.single i 1)) * mu k l

theorem taylorCoeffAt_theta_zero_eq_zero (hp3 : 3 ≤ p) (hHT : isHodgeTateDatum p dA eA actA cA upA) {m : ℕ}
    (hze : ∀ i, ze i ^ (p ^ m) = 1) {th : Fin (dA + 1) → padicComplexPowerSeries p (dA + 1 + eA)}
    {u : Fin eA → padicComplexPowerSeries p (dA + 1 + eA)} (hL : isLogHodgeTateDecomposition p dA eA cA upA th u) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r) (j : Fin (dA + 1)) :
    taylorCoeffAt (fun i => ze i - 1) (th j) 0 = 0 := by
  have hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p :=
    AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)
  have hz1 : ∀ i, (1 + (ze i - 1)) ^ (p ^ (m + 1)) = 1 := fun i => by
    rw [add_sub_cancel, pow_succ, pow_mul, hze i, one_pow]
  exact a_th_z hHT hL hD0 (congruenceLevelSet_open hHT.1 hHT.2.1 (m + 1)) (by omega) hz1
    (fun σ hσ => hσ) hr0 hr1 hz j

theorem torsionPullbackCp_theta (hp3 : 3 ≤ p) (hHT : isHodgeTateDatum p dA eA actA cA upA) (hq : preservesLattice q) {m : ℕ}
    (hze : ∀ i, ze i ^ (p ^ m) = 1) {th : Fin (dA + 1) → padicComplexPowerSeries p (dA + 1 + eA)}
    {u : Fin eA → padicComplexPowerSeries p (dA + 1 + eA)} (hL : isLogHodgeTateDecomposition p dA eA cA upA th u)
    {lam : Fin (dA + 1) → Cp} {mu : Fin eA → Fin S.e → Cp} (hW : quotientWeights O cA upA q lam mu)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r) (j : Fin (dA + 1)) :
    torsionPullbackCp O Y q ze (th j) = C (lam j) * Y.sF := by
  classical
  obtain ⟨hthm, humem⟩ := logCoordinates_mem_tateAlgebra hHT hL hr0 hr1
  set D : Fin (dA + 1) → S.PS := fun j => torsionPullbackCp O Y q ze (th j) - C (lam j) * Y.sF with hD
  set D' : Fin eA → S.PS := fun k => torsionPullbackCp O Y q ze (u k) - ∑ l, C (mu k l) * Y.uF l with hD'
  have hlin : ∀ i, (∑ mm, C (S.lin (quotientBasisImage O q i) mm) * AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafCoordinates Y mm) =
      ∑ j, C (O.io (cA j (Pi.single i 1))) * (C (lam j) * Y.sF) +
        ∑ k, C (O.io (upA k (Pi.single i 1))) * ∑ l, C (mu k l) * Y.uF l := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [W4Base.lin, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.leafCoordinates, Fin.cons_zero, Fin.cons_succ]
    rw [hW.1 i]
    simp only [hW.2 i]
    rw [map_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    · simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  have hlog : ∀ i, torsionPullbackCp O Y q ze (logOneAddX₂ p i) = ∑ j, C (O.io (cA j (Pi.single i 1))) * torsionPullbackCp O Y q ze (th j) +
      ∑ k, C (O.io (upA k (Pi.single i 1))) * torsionPullbackCp O Y q ze (u k) := by
    intro i
    have hm1 : ∀ j ∈ (Finset.univ : Finset (Fin (dA + 1))),
        C (cA j (Pi.single i 1)) * th j ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r :=
      fun j _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (hthm j)
    have hm2 : ∀ k ∈ (Finset.univ : Finset (Fin eA)),
        C (upA k (Pi.single i 1)) * u k ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r :=
      fun k _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (humem k)
    rw [hL i, torsionPullbackCp_add hq hr0 hz (Subring.sum_mem _ hm1) (Subring.sum_mem _ hm2),
      torsionPullbackCp_sum O Y hq hr0 hz _ _ hm1, torsionPullbackCp_sum O Y hq hr0 hz _ _ hm2]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => torsionPullbackCp_C_mul O Y hq hr0 hz _ (hthm j)
    · exact Finset.sum_congr rfl fun k _ => torsionPullbackCp_C_mul O Y hq hr0 hz _ (humem k)
  have hrel : ∀ i k', ∑ j, C (O.io (cA j (Pi.single i 1))) * pderiv (R := Cp) k' (D j) +
      ∑ k, C (O.io (upA k (Pi.single i 1))) * pderiv (R := Cp) k' (D' k) = 0 := by
    intro i k'
    have h1 := pderiv_torsionPullbackCp_log O Y hq hr0 hr1 hz i k'
    rw [hlog i, hlin i] at h1
    simp only [map_add, map_sum, mvPowerSeries_pderiv_C_mul] at h1
    simp only [hD, hD', map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [sub_add_sub_comm, h1]
    simp only [map_sum, mvPowerSeries_pderiv_C_mul, sub_self]
  have hco : ∀ k' I, (fun j => coeff I (pderiv (R := Cp) k' (D j))) = 0 ∧
      (fun k => coeff I (pderiv (R := Cp) k' (D' k))) = 0 := by
    intro k' I
    refine lieCoordMatrix_injective hHT O.io _ _ fun i => ?_
    have := congrArg (coeff I) (hrel i k')
    simpa only [map_add, map_sum, coeff_C_mul, map_zero] using this
  have hpd : ∀ k', pderiv (R := Cp) k' (D j) = 0 := fun k' => by
    ext I
    simpa using congrFun (hco k' I).1 j
  have hc : constantCoeff (D j) = 0 := by
    simp only [hD]
    rw [map_sub, constantCoeff_torsionPullbackCp O Y hq, taylorCoeffAt_theta_zero_eq_zero hp3 hHT hze hL hr0 hr1 hz j, map_zero, map_mul,
      constantCoeff_C, Y.leafCoord_constantCoeff, mul_zero, sub_zero]
  exact sub_eq_zero.1 (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.eq_zero_of_pderiv hc hpd)

theorem torsionPullbackCp_euler (hp3 : 3 ≤ p) (hHT : isHodgeTateDatum p dA eA actA cA upA) (hq : preservesLattice q) {m : ℕ}
    (hze : ∀ i, ze i ^ (p ^ m) = 1) {th : Fin (dA + 1) → padicComplexPowerSeries p (dA + 1 + eA)}
    {u : Fin eA → padicComplexPowerSeries p (dA + 1 + eA)} (hL : isLogHodgeTateDecomposition p dA eA cA upA th u)
    {lam : Fin (dA + 1) → Cp} {mu : Fin eA → Fin S.e → Cp} (hW : quotientWeights O cA upA q lam mu)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r) {f : padicComplexPowerSeries p (dA + 1 + eA)}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r) :
    torsionPullbackCp O Y q ze (senDerivation₂ p dA eA cA th f) = Y.sF * Y.ds (torsionPullbackCp O Y q ze f) := by
  classical
  obtain ⟨hthm, -⟩ := logCoordinates_mem_tateAlgebra hHT hL hr0 hr1
  have hth := torsionPullbackCp_theta O Y hp3 hHT hq hze hL hW hr0 hr1 hz
  have hwm : ∀ i, (∑ j, C (cA j (Pi.single i 1)) * th j) ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r :=
    fun i => Subring.sum_mem _ fun j _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (hthm j)
  have hw : ∀ i, torsionPullbackCp O Y q ze (∑ j, C (cA j (Pi.single i 1)) * th j) =
      C (S.be (quotientBasisImage O q i)) * Y.sF := by
    intro i
    rw [torsionPullbackCp_sum O Y hq hr0 hz _ _ fun j _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (hthm j)]
    simp only [torsionPullbackCp_C_mul O Y hq hr0 hz _ (hthm _), hth]
    rw [hW.1 i, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
  have h1X : ∀ i, (1 + X i : padicComplexPowerSeries p (dA + 1 + eA)) ∈ tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r :=
    fun i => add_mem (Subring.one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i)
  have hterm : ∀ i, (1 + X i) * (∑ j, C (cA j (Pi.single i 1)) * th j) * pderiv (R := ℂ_[p]) i f ∈
      tateAlgebraEqualRadius ℂ_[p] (dA + 1 + eA) r :=
    fun i => Subring.mul_mem _ (Subring.mul_mem _ (h1X i) (hwm i)) (a_pderiv_mem hr0 hf i)
  unfold senDerivation₂
  rw [torsionPullbackCp_sum O Y hq hr0 hz _ _ fun i _ => hterm i, ds_torsionPullbackCp O Y hq hr0 hr1 hz hf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torsionPullbackCp_mul hq hr0 hz (Subring.mul_mem _ (h1X i) (hwm i)) (a_pderiv_mem hr0 hf i),
    torsionPullbackCp_mul hq hr0 hz (h1X i) (hwm i),
    torsionPullbackCp_add hq hr0 hz (Subring.one_mem _) (X_mem_tateAlgebraEqualRadius₃ r i), torsionPullbackCp_one hq,
    torsionPullbackCp_X hq hr0 hz i, hw i, ds_torsionSubstVar O Y hq]
  ring

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
