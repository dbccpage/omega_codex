import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.LogarithmCoordinates

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1 AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] {h g : ℕ}

theorem cl_step (b : Fin g → Fin h → K) (β : Fin g → ℕ → Fin g → K) (v : Fin g → Fin h → K)
    (hvli : LinearIndependent K v) (hv : ∀ k, v k = ∑ j : Fin g, β k 0 j • b j)
    (hspan : ∀ j, b j ∈ Submodule.span K (Set.range v)) (hB : B5 v)
    (hint : ∀ z' : Fin g → PowerSeries K, (∀ k, PowerSeries.constantCoeff (z' k) = 0) →
      (∀ k, HasIntegralCoeffs₄ (z' k)) →
      ∀ l, HasIntegralCoeffs₄ (ex1 (-combinationCoordinate b (fun j => MvPowerSeries.subst z' (cl_l p β j)) l)))
    {z : Fin g → PowerSeries K} (hz : ∀ k, PowerSeries.constantCoeff (z k) = 0)
    (hI : ∀ l, HasIntegralCoeffs₄ (ex1 (combinationCoordinate b (fun j => MvPowerSeries.subst z (cl_l p β j)) l)))
    {n : ℕ} (hn : 1 ≤ n) (ih : ∀ m < n, ∀ k, ‖PowerSeries.coeff m (z k)‖ ≤ 1) (k : Fin g) :
    ‖PowerSeries.coeff n (z k)‖ ≤ 1 := by
  classical
  set z' : Fin g → PowerSeries K := fun k => (PowerSeries.trunc n (z k) : PowerSeries K)
    with hz'def
  have hco : ∀ k m, PowerSeries.coeff m (z' k) =
      if m < n then PowerSeries.coeff m (z k) else 0 := by
    intro k m
    simp only [hz'def, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  have hz' : ∀ k, PowerSeries.constantCoeff (z' k) = 0 := by
    intro k
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hco, if_pos (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hz k]
  have hz'i : ∀ k, HasIntegralCoeffs₄ (z' k) := by
    intro k m
    rw [hco]
    split_ifs with hm
    · exact ih m hm k
    · simp
  have hd : ∀ k, PowerSeries.X ^ n ∣ z k - z' k := by
    intro k
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm => ?_
    rw [map_sub, hco, if_pos hm, sub_self]
  have hzn : ∀ k, PowerSeries.coeff n (z' k) = 0 := fun k => by rw [hco, if_neg (lt_irrefl n)]
  set Dm : ℕ → Fin g → K := fun m j => PowerSeries.coeff m (MvPowerSeries.subst z (cl_l p β j)) -
    PowerSeries.coeff m (MvPowerSeries.subst z' (cl_l p β j)) with hDm
  set c : Fin h → PowerSeries K := fun l =>
    combinationCoordinate b (fun j => MvPowerSeries.subst z (cl_l p β j)) l +
      -combinationCoordinate b (fun j => MvPowerSeries.subst z' (cl_l p β j)) l with hcdef
  have hcm : ∀ m, (fun l => PowerSeries.coeff m (c l)) = ∑ j : Fin g, Dm m j • b j := by
    intro m
    funext l
    rw [Finset.sum_apply]
    simp only [hcdef, combinationCoordinate, map_add, map_neg, map_sum, map_smul, smul_eq_mul, Pi.smul_apply]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hspanm : ∀ m, (fun l => PowerSeries.coeff m (c l)) ∈ Submodule.span K (Set.range v) := by
    intro m
    rw [hcm]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hspan j)
  have hlt : ∀ m < n, ∀ l, PowerSeries.coeff m (c l) = 0 := by
    intro m hm l
    have e := congrFun (hcm m) l
    rw [e, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    try simp only [hDm]
    rw [cl_coeff_D_lt p β hz hz' hd j hm, sub_self, zero_mul]
  have hci : ∀ l, HasIntegralCoeffs₄ (ex1 (c l)) := by
    intro l
    have e : ex1 (c l) = ex1 (combinationCoordinate b (fun j => MvPowerSeries.subst z (cl_l p β j)) l) *
        ex1 (-combinationCoordinate b (fun j => MvPowerSeries.subst z' (cl_l p β j)) l) :=
      cleanQuotient_lemma3 (constantCoeff_combinationCoordinate b (fun j => cl_const_subst_l p hz β j) l)
        (by rw [map_neg, constantCoeff_combinationCoordinate b (fun j => cl_const_subst_l p hz' β j) l, neg_zero])
    rw [e, hasIntegralCoeffs_iff_mem_integralSeriesSubring]
    exact Subring.mul_mem _ ((hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mp (hI l)) ((hasIntegralCoeffs_iff_mem_integralSeriesSubring _).mp (hint z' hz' hz'i l))
  obtain ⟨o, ho, hoeq⟩ := hB c n hn hspanm hlt hci
  have hval : (fun l => PowerSeries.coeff n (c l)) = ∑ k, PowerSeries.coeff n (z k) • v k := by
    rw [hcm]
    simp only [hDm, cl_coeff_D_eq p β hz hz' hd, hzn, sub_zero, hv, Finset.smul_sum,
      Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have hlin := Fintype.linearIndependent_iff.mp hvli (fun k => PowerSeries.coeff n (z k) - o k)
    (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [← hval, ← hoeq, sub_self]) k
  rw [sub_eq_zero.mp hlin]
  exact ho k

theorem cl_one (b : Fin g → Fin h → K) (β : Fin g → ℕ → Fin g → K) (v : Fin g → Fin h → K)
    (hvli : LinearIndependent K v) (hv : ∀ k, v k = ∑ j : Fin g, β k 0 j • b j)
    (hspan : ∀ j, b j ∈ Submodule.span K (Set.range v)) (hB : B5 v)
    (hint : ∀ z' : Fin g → PowerSeries K, (∀ k, PowerSeries.constantCoeff (z' k) = 0) →
      (∀ k, HasIntegralCoeffs₄ (z' k)) →
      ∀ l, HasIntegralCoeffs₄ (ex1 (-combinationCoordinate b (fun j => MvPowerSeries.subst z' (cl_l p β j)) l)))
    {z : Fin g → PowerSeries K} (hz : ∀ k, PowerSeries.constantCoeff (z k) = 0)
    (hI : ∀ l, HasIntegralCoeffs₄ (ex1 (combinationCoordinate b (fun j => MvPowerSeries.subst z (cl_l p β j)) l))) (k : Fin g) :
    HasIntegralCoeffs₄ (z k) := by
  have main : ∀ n, ∀ m < n, ∀ k, ‖PowerSeries.coeff m (z k)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact ih m hm k
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hz k, norm_zero]
        exact zero_le_one
      exact cl_step p b β v hvli hv hspan hB hint hz hI hm0 ih k
  exact fun m => main (m + 1) m (Nat.lt_succ_self m) k

end

end AbsoluteGrothendieck.TiltCurvesLeaf
