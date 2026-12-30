import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.XiElement

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {h : ℕ}

theorem ac_one_coeff_le (n : ℕ) : ‖(1 : WittVector p E).coeff n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [WittVector.one_coeff_zero]
  · simp [WittVector.one_coeff_eq_of_pos _ _ _ hn]

theorem ac_mulVec_col (A B : Matrix (Fin h) (Fin h) (WittVector p E)) (l k : Fin h) :
    (A.mulVec (fun m : Fin h => B m k)) l = (A * B) l k := by
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem tilt_inN_of_le (T : Tilt p K E) (LL : Submodule K (Fin h → K)) {i j : ℕ} (hij : i ≤ j)
    {y : Fin h → WittVectorUnitBall p E} (hy : T.MemThetaFiltration LL j y) : T.MemThetaFiltration LL i y :=
  fun n hn => hy n (lt_of_lt_of_le hn hij)

theorem ac_col (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    {G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)} (hN : T.IsThetaFiltrationGenerator LL G Gi) (j : ℕ) (k : Fin h) :
    ∃ y : Fin h → WittVectorUnitBall p E, (∀ l : Fin h, G j l k = inc p E (y l)) ∧ T.MemThetaFiltration LL j y := by
  have h1 : Gi j * G j = 1 := mul_eq_one_comm.1 (hN.2.1 j)
  refine (hN.2.2 j (fun m : Fin h => G j m k)).1 fun l n => ?_
  rw [ac_mulVec_col, h1, Matrix.one_apply]
  split_ifs
  · exact ac_one_coeff_le n
  · simp

theorem ac_int_of_N (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    {G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)} (hN : T.IsThetaFiltrationGenerator LL G Gi) (j : ℕ)
    (y : Fin h → WittVectorUnitBall p E) (hy : T.MemThetaFiltration LL j y) (l : Fin h) (n : ℕ) :
    ‖(((Gi j).mulVec (fun m : Fin h => inc p E (y m))) l).coeff n‖ ≤ 1 :=
  (hN.2.2 j _).2 ⟨y, fun _ => rfl, hy⟩ l n

theorem intM_inv_mul_of_le (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    {G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)} (hN : T.IsThetaFiltrationGenerator LL G Gi) (i j : ℕ)
    (hij : i ≤ j) : HasIntegralWittEntries p (Gi i * G j) := by
  intro l k n
  obtain ⟨y, hyG, hy⟩ := ac_col T LL hN j k
  have e : (fun m : Fin h => G j m k) = fun m : Fin h => inc p E (y m) := funext hyG
  rw [← ac_mulVec_col, e]
  exact ac_int_of_N T LL hN i y (tilt_inN_of_le T LL hij hy) l n

theorem intM_mu_smul_inv_mul [CharP E p] (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    {G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)} (hN : T.IsThetaFiltrationGenerator LL G Gi) (i j : ℕ) :
    HasIntegralWittEntries p (T.mu i • (Gi j * G i)) := by
  intro l k n
  obtain ⟨y, hyG, hy⟩ := ac_col T LL hN i k
  set a : WittVectorUnitBall p E := WittVector.teichmuller p (T.eps i) - 1 with ha
  have hz : T.MemThetaFiltration LL j (fun m : Fin h => a * y m) := by
    intro n' _
    simp only [tilt_thetaN_mul]
    have e : (fun l : Fin h => T.thetaFrobeniusIterate n' a * T.thetaFrobeniusIterate n' (y l)) =
        T.thetaFrobeniusIterate n' a • (fun l : Fin h => T.thetaFrobeniusIterate n' (y l)) := by
      funext l; simp
    rw [e]
    rcases lt_or_ge n' i with hlt | hge
    · exact LL.smul_mem _ (hy n' hlt)
    · rw [ha, tilt_thetaN_teichmuller_eps_sub_one T i n' hge, zero_smul]
      exact LL.zero_mem
  have e : (T.mu i • (Gi j * G i)) l k =
      ((Gi j).mulVec (fun m : Fin h => inc p E (a * y m))) l := by
    rw [Matrix.smul_apply, ← ac_mulVec_col, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, ← hyG]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Tilt.mu]
    ring
  rw [e]
  exact ac_int_of_N T LL hN j _ hz l n

end

end AbsoluteGrothendieck.TiltCurvesLeaf
