import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.AlgebraicStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogBoundedDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem constantCoeff_log_one_add_X {h : ℕ} (i : Fin h) : constantCoeff (logOneAddX₂ p i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  show (if (0 : Fin h →₀ ℕ) = Finsupp.single i ((0 : Fin h →₀ ℕ) i) ∧ 0 < (0 : Fin h →₀ ℕ) i
    then _ else _) = 0
  rw [if_neg]
  rintro ⟨_, h⟩
  simp at h

variable (p) in
theorem thetaNoConstantTerm_holds : thetaNoConstantTerm p := by
  intro d e act c up th uu hHT hlog j
  rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.th_eq_logCoordinate_castAdd hHT hlog j, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.invMatrixLogCoordinate, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, constantCoeff_log_one_add_X, mul_zero]

theorem exists_eq_single_of_degree_eq_one₂ {h : ℕ} {d : Fin h →₀ ℕ} (hd : d.degree = 1) :
    ∃ i, d = Finsupp.single i 1 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hd0 (Finsupp.ext hc)
  refine ⟨i, ?_⟩
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    omega
  have hsplit : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
  have hdeg : (d - Finsupp.single i 1).degree = 0 := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, hd] at this
    have h1 : (Finsupp.single i 1 : Fin h →₀ ℕ).degree = 1 := by simp
    rw [h1] at this
    omega
  rw [Finsupp.degree_eq_zero_iff] at hdeg
  rw [hsplit, hdeg, zero_add]

theorem coeff_single_mul_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {h : ℕ} (A B : MvPowerSeries (Fin h) R)
    (hA : constantCoeff A = 0) (m : Fin h) :
    coeff (Finsupp.single m 1) (A * B) = coeff (Finsupp.single m 1) A * constantCoeff B := by
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, hA]

theorem coeff_single_one_add_X_pow_sub_one {R : Type*} [CommRing R] {h : ℕ} (i m : Fin h) :
    coeff (Finsupp.single m 1) ((1 + X i) ^ p - 1 : MvPowerSeries (Fin h) R) =
      if i = m then (p : R) else 0 := by
  have key : ∀ g : MvPowerSeries (Fin h) R,
      coeff (Finsupp.single m 1) g = constantCoeff (pderiv (R := R) m g) := by
    intro g
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp
  rw [key, map_sub, pderiv_one, sub_zero, pderiv_pow, map_add, pderiv_one, zero_add]
  classical
  rw [pderiv_X]
  by_cases him : i = m
  · subst him
    simp
  · rw [if_neg him, Pi.single_eq_of_ne him, mul_zero, map_zero]

theorem coeff_single_one_mulPPullback {R : Type*} [CommRing R] {h : ℕ} (f : MvPowerSeries (Fin h) R) (m : Fin h) :
    coeff (Finsupp.single m 1) (mulPPullback p R f) = (p : R) * coeff (Finsupp.single m 1) f := by
  classical
  have ha : ∀ s, constantCoeff ((1 + X s) ^ p - 1 : MvPowerSeries (Fin h) R) = 0 := fun s => by simp
  unfold mulPPullback
  rw [coeff_subst (hasSubst_one_add_X_pow_sub_one p R h), finsum_eq_single _ (Finsupp.single m 1)]
  · rw [Finsupp.prod_single_index (by simp), pow_one, coeff_single_one_add_X_pow_sub_one, if_pos rfl, smul_eq_mul,
      mul_comm]
  · intro d hd
    rcases Nat.lt_or_ge d.degree 2 with h2 | h2
    · rcases Nat.lt_or_ge d.degree 1 with h1 | h1
      · have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
        subst this
        simp [coeff_one, Ne.symm hd]
      · obtain ⟨s, rfl⟩ := exists_eq_single_of_degree_eq_one₂ (show d.degree = 1 by omega)
        rw [Finsupp.prod_single_index (by simp), pow_one, coeff_single_one_add_X_pow_sub_one, if_neg, smul_zero]
        rintro rfl
        exact hd rfl
    · have hord : (2 : ℕ∞) ≤ order (d.prod fun s e => ((1 + X s) ^ p - 1 : MvPowerSeries (Fin h) R) ^ e) := by
        refine le_trans ?_ (le_order_prod _ _)
        calc (2 : ℕ∞) ≤ (d.degree : ℕ∞) := by exact_mod_cast h2
          _ = ∑ s ∈ d.support, ((d s : ℕ) : ℕ∞) := by
              rw [← Nat.cast_sum]; rfl
          _ ≤ ∑ s ∈ d.support, order (((1 + X s) ^ p - 1 : MvPowerSeries (Fin h) R) ^ d s) := by
              refine Finset.sum_le_sum fun s _ => ?_
              exact le_order_pow_of_constantCoeff_eq_zero _ (ha s)
      have h0 : coeff (Finsupp.single m 1)
          (d.prod fun s e => ((1 + X s) ^ p - 1 : MvPowerSeries (Fin h) R) ^ e) = 0 := by
        refine coeff_of_lt_order (lt_of_lt_of_le ?_ hord)
        have : (Finsupp.single m 1 : Fin h →₀ ℕ).degree = 1 := by simp
        rw [this]
        norm_num
      rw [h0, smul_zero]

theorem lin_E {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {uu : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hHT : isHodgeTateDatum p d e act c up) (hlog : isLogHodgeTateDecomposition p d e c up th uu) (f : padicComplexPowerSeries p (d + 1 + e))
    (m : Fin (d + 1 + e)) :
    coeff (Finsupp.single m 1) (senDerivation₂ p d e c th f) =
      ∑ i, (∑ j, c j (Pi.single i 1) * AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv c up (Fin.castAdd e j) m) *
        constantCoeff (pderiv (R := ℂ_[p]) i f) := by
  have hth0 := thetaNoConstantTerm_holds p d e act c up th uu hHT hlog
  unfold senDerivation₂
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ0 : constantCoeff (∑ j, C (c j (Pi.single i 1)) * th j : padicComplexPowerSeries p (d + 1 + e)) = 0 := by
    simp [map_sum, hth0]
  have hA0 : constantCoeff ((1 + X i) * ∑ j, C (c j (Pi.single i 1)) * th j : padicComplexPowerSeries p (d + 1 + e)) = 0 := by
    rw [map_mul, hQ0, mul_zero]
  rw [coeff_single_mul_of_constantCoeff_eq_zero _ _ hA0, mul_comm (1 + X i), coeff_single_mul_of_constantCoeff_eq_zero _ _ hQ0]
  congr 1
  simp only [map_add, map_one, constantCoeff_X, add_zero, mul_one, map_sum, coeff_C_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.th_eq_logCoordinate_castAdd hHT hlog j, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.coeff_single_logCoordinate]

variable (p) in
theorem noLinearTermOfConstant_holds : noLinearTermOfConstant p := by
  intro d e act c up T0 b th uu κ hHT hlog hD i0
  set N := AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv c up with hN
  set β : padicRationalSpace p (d + 1 + e) := fun i => ((coeff (Finsupp.single i 1) b : ℤ_[p]) : ℚ_[p]) with hβ
  have hpne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm : ∀ m, ∑ j, N (Fin.castAdd e j) m * c j β = 0 := by
    intro m
    have h1 := congrArg (coeff (Finsupp.single m 1)) hD
    rw [map_sub, map_sub, coeff_C_mul, mulPPullbackCp, coeff_single_one_mulPPullback, coeff_C,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), lin_E hHT hlog] at h1
    have h2 : ∑ i, (∑ j, c j (Pi.single i 1) * N (Fin.castAdd e j) m) *
        constantCoeff (pderiv (R := ℂ_[p]) i (seriesPadicIntToCp p b)) = 0 := by
      rw [← sub_eq_zero.mpr (show (coeff (Finsupp.single m 1) T0 : ℂ_[p]) =
        (p : ℂ_[p])⁻¹ * ((p : ℂ_[p]) * coeff (Finsupp.single m 1) T0) by
          rw [← mul_assoc, inv_mul_cancel₀ hpne, one_mul])]
      linear_combination -h1
    rw [← h2]
    have hc : ∀ j, c j β = ∑ i, algebraMap ℚ_[p] ℂ_[p] (β i) * c j (Pi.single i 1) := fun j =>
      AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c j) (hHT.2.2.1 j) β
    have hd : ∀ i, constantCoeff (pderiv (R := ℂ_[p]) i (seriesPadicIntToCp p b)) = algebraMap ℚ_[p] ℂ_[p] (β i) := by
      intro i
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, seriesPadicIntToCp, coeff_map]
      simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one]
      rfl
    simp only [hc, hd, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set w : Fin (d + 1 + e) → ℂ_[p] := Fin.append (fun j => c j β) (fun _ => 0) with hw
  have hwN : Matrix.vecMul w N = 0 := by
    funext m
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    rw [Fin.sum_univ_add]
    simp only [hw, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← hm m]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hw0 : w = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrix c up)) hwN
    simp only [Matrix.vecMul_vecMul, hN, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.linearFormMatrixInv_mul hHT, Matrix.vecMul_one,
      Matrix.zero_vecMul] at this
    exact this
  have hcj : ∀ j, c j β = 0 := by
    intro j
    have := congrFun hw0 (Fin.castAdd e j)
    simpa [hw] using this
  have hβ0 := hHT.2.2.2.2.1 β hcj
  have := congrFun hβ0 i0
  simp only [hβ, Pi.zero_apply] at this
  exact PadicInt.coe_eq_zero.mp this

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
