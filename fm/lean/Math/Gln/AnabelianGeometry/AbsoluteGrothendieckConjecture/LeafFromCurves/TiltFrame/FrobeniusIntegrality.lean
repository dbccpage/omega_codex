import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.ColumnIntegrality

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharP E p] {h : ℕ}

theorem ac_inc_frob (x : WittVectorUnitBall p E) :
    inc p E (WittVector.frobenius x) = WittVector.frobenius (inc p E x) := by
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.frobenius_eq_map_frobenius]
  ext n
  simp [inc, WittVector.map_coeff, frobenius_def]

theorem ac_frob_coeff_le (w : WittVector p E) (n : ℕ) (hw : ‖w.coeff n‖ ≤ 1) :
    ‖(WittVector.frobenius w).coeff n‖ ≤ 1 := by
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_coeff, frobenius_def, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hw

instance ac_perf [IsAlgClosed E] : PerfectRing (ultrametricClosedUnitBallSubring E) p :=
  PerfectRing.ofSurjective (ultrametricClosedUnitBallSubring E) p (fun x => by
    obtain ⟨y, hy⟩ := surjective_frobenius E p (x : E)
    have hy' : y ^ p = (x : E) := by simpa [frobenius_def] using hy
    have hn : ‖y‖ ≤ 1 := by
      have h1 : ‖y‖ ^ p ≤ 1 := by rw [← norm_pow, hy']; exact x.2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero).1 h1
    refine ⟨⟨y, hn⟩, Subtype.ext ?_⟩
    simp [frobenius_def, hy'])

theorem intM_inv_mul_frobenius_succ (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    {G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)} (hN : T.IsThetaFiltrationGenerator LL G Gi) (j : ℕ) :
    HasIntegralWittEntries p (Gi j * (G (j + 1)).map WittVector.frobenius) := by
  intro l k n
  obtain ⟨y, hyG, hy⟩ := ac_col T LL hN (j + 1) k
  have hz : T.MemThetaFiltration LL j (fun m : Fin h => WittVector.frobenius (y m)) := by
    intro n' hn'
    simp only [tilt_thetaN_frobenius]
    exact hy (n' + 1) (by omega)
  have e : (fun m : Fin h => (G (j + 1)).map WittVector.frobenius m k) =
      fun m : Fin h => inc p E (WittVector.frobenius (y m)) := by
    funext m
    rw [Matrix.map_apply, hyG m, ac_inc_frob]
  rw [← ac_mulVec_col, e]
  exact ac_int_of_N T LL hN j _ hz l n

theorem intM_xi_smul_frobenius_inv_succ_mul [IsAlgClosed E] (T : Tilt p K E) (LL : Submodule K (Fin h → K))
    {G Gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p E)} (hN : T.IsThetaFiltrationGenerator LL G Gi) (j : ℕ) :
    HasIntegralWittEntries p (inc p E (∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 0) ^ i) •
      ((Gi (j + 1)).map WittVector.frobenius * G j)) := by
  intro l k n
  obtain ⟨y, hyG, hy⟩ := ac_col T LL hN j k
  have hsurj := (WittVector.frobenius_bijective p (ultrametricClosedUnitBallSubring E)).2
  choose u hu using fun m : Fin h => hsurj (y m)
  set x1 : WittVectorUnitBall p E := ∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 1) ^ i with hx1
  set x0 : WittVectorUnitBall p E := ∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 0) ^ i with hx0
  have hzf : ∀ m : Fin h, WittVector.frobenius (x1 * u m) = x0 * y m := by
    intro m
    rw [map_mul, hx1, ac_frob_xi, hu m]
  have hz : T.MemThetaFiltration LL (j + 1) (fun m : Fin h => x1 * u m) := by
    intro n' hn'
    rcases n' with _ | m
    · have e : (fun l : Fin h => T.thetaFrobeniusIterate 0 (x1 * u l)) = 0 := by
        funext l
        rw [tilt_thetaN_mul]
        have h0 : T.thetaFrobeniusIterate 0 x1 = 0 := by
          simp only [Tilt.thetaFrobeniusIterate, Function.iterate_zero, id]
          exact ac_th_xi T
        rw [h0, zero_mul]
        rfl
      rw [e]
      exact LL.zero_mem
    · have e : (fun l : Fin h => T.thetaFrobeniusIterate (m + 1) (x1 * u l)) =
          T.thetaFrobeniusIterate m x0 • (fun l : Fin h => T.thetaFrobeniusIterate m (y l)) := by
        funext l
        rw [← tilt_thetaN_frobenius, hzf, tilt_thetaN_mul]
        simp
      rw [e]
      exact LL.smul_mem _ (hy m (by omega))
  have e : (inc p E x0 • ((Gi (j + 1)).map WittVector.frobenius * G j)) l k =
      WittVector.frobenius (((Gi (j + 1)).mulVec (fun m : Fin h => inc p E (x1 * u m))) l) := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul WittVector.frobenius, ← ac_inc_frob, hzf m, map_mul (inc p E), ← hyG m]
    ring
  rw [e]
  exact ac_frob_coeff_le _ n (ac_int_of_N T LL hN (j + 1) _ hz l n)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
