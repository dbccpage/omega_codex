import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.OneVariable

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1 AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] {h g : ℕ}

theorem cl_subst_ex (zp : ℚ_[p] →+* K) (b : Fin g → Fin h → K) {τ : Type}
    {w : Fin g → MvPowerSeries τ K} (hw : ∀ i, MvPowerSeries.constantCoeff (w i) = 0)
    (a : Fin h → ℚ_[p]) :
    MvPowerSeries.subst w (ex p zp b a) =
      formalExp (∑ i : Fin g, (∑ l : Fin h, zp (a l) * b i l) • w i) := by
  have hs : MvPowerSeries.HasSubst w := MvPowerSeries.hasSubst_of_constantCoeff_zero hw
  have h0 : MvPowerSeries.constantCoeff (∑ i : Fin g, MvPowerSeries.C (∑ l : Fin h, zp (a l) * b i l) *
      MvPowerSeries.X i : MvPowerSeries (Fin g) K) = 0 := by
    simp
  rw [ex, ← cleanQuotient_lemma5, subst_formalExp hs h0]
  congr 1
  rw [← MvPowerSeries.coe_substAlgHom hs, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_C, MvPowerSeries.subst_X hs,
    MvPowerSeries.smul_eq_C_mul]

theorem cl_smul_l (β : Fin g → ℕ → Fin g → K) (α : Fin g → K) :
    ∑ i : Fin g, α i • cl_l p β i = cl_L fun k => lg p fun n => ∑ i : Fin g, α i * β k n i := by
  simp only [cl_l, cl_L, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [logSeries_sum_mul, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X k)]
  simp only [map_sum, map_smul]

theorem cl_four (zp : ℚ_[p] →+* K) (hzp : ∀ x : ℚ_[p], ‖zp x‖ = ‖x‖) (b : Fin g → Fin h → K)
    (c : Fin g → ℕ → Fin h → K) (β : Fin g → ℕ → Fin g → K)
    (hβ : ∀ k n, ∑ j : Fin g, β k n j • b j = c k n)
    (hc : ∀ k l, HasIntegralCoeffs₄ (ex1 (lg p fun n => c k n l))) (a : Fin h → ℤ_[p]) :
    HasIntegralCoeffs₃ (MvPowerSeries.subst (cl_l p β) (ex p zp b fun i => (a i : ℚ_[p]))) := by
  rw [cl_subst_ex p zp b (cl_const_l p β), cl_smul_l]
  have e : ∀ k, (lg p fun n => ∑ i : Fin g, (∑ l : Fin h, zp (a l : ℚ_[p]) * b i l) * β k n i) =
      ∑ l : Fin h, zp (a l : ℚ_[p]) • lg p fun n => c k n l := by
    intro k
    rw [← logSeries_sum_mul]
    congr 1
    funext n
    rw [← hβ k n]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [e]
  exact cl_int_L (fun k => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun l _ => cl_const_smul _ (constantCoeff_logSeries₂ p _))
    fun k => hasIntegralCoeffs_exp_sum_padicInt_smul p zp hzp (fun l => constantCoeff_logSeries₂ p _) (fun l => hc k l) a

theorem cl_alpha_single (zp : ℚ_[p] →+* K) (b : Fin g → Fin h → K) {τ : Type}
    (w : Fin g → MvPowerSeries τ K) (ε : ℤ_[p]) (l : Fin h) :
    ∑ i : Fin g, (∑ l' : Fin h, zp (((Pi.single l ε : Fin h → ℤ_[p]) l' : ℤ_[p]) : ℚ_[p]) * b i l') • w i =
      zp (ε : ℚ_[p]) • combinationCoordinate b w l := by
  classical
  rw [combinationCoordinate, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    simp [hl']
  · simp

theorem combinationCoordinate_int (zp : ℚ_[p] →+* K) (hzp : ∀ x : ℚ_[p], ‖zp x‖ = ‖x‖) (b : Fin g → Fin h → K)
    (c : Fin g → ℕ → Fin h → K) (β : Fin g → ℕ → Fin g → K)
    (hβ : ∀ k n, ∑ j : Fin g, β k n j • b j = c k n)
    (hc : ∀ k l, HasIntegralCoeffs₄ (ex1 (lg p fun n => c k n l))) {τ : Type} {z : Fin g → MvPowerSeries τ K}
    (hz : ∀ k, MvPowerSeries.constantCoeff (z k) = 0) (hzi : ∀ k, z k ∈ integralSeriesSubring (K := K) τ)
    (ε : ℤ_[p]) (l : Fin h) :
    HasIntegralCoeffs₃ (formalExp (zp (ε : ℚ_[p]) • combinationCoordinate b (fun j => MvPowerSeries.subst z (cl_l p β j)) l)) := by
  have hs : MvPowerSeries.HasSubst z := MvPowerSeries.hasSubst_of_constantCoeff_zero hz
  have h4 := cl_four p zp hzp b c β hβ hc (Pi.single l ε)
  have hint := subst_int hs hzi h4
  rw [MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (cl_const_l p β)) hs,
    cl_subst_ex p zp b (fun j => cl_const_subst_l p hz β j), cl_alpha_single] at hint
  exact hint

end

end AbsoluteGrothendieck.TiltCurvesLeaf
