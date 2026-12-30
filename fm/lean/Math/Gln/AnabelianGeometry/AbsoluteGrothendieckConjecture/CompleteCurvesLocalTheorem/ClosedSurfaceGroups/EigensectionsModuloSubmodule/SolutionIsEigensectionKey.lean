import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.EigensectionsModuloSubmodule.ClassCoordinates

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {W : Matrix (Fin R) (Fin q) (PowerSeries CC)}
  {La : Matrix (Fin m) (Fin R) (PowerSeries CC)} {La' : Matrix (Fin q) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

theorem sc_key (H : holomorphicClosureProperties₂ β) (hB : EigBasis p β T xs ws) {a : Fin q → CC} (hW : ∀ j, IsEig β T (a j) fun r => W r j)
    (hWi : ∀ k, W.mulVec k = 0 → k = 0) (x : CC) (Y : Fin R → PowerSeries CC) (G : PowerSeries CC)
    (hY : ∀ i, Hol β (Y i)) (hG : Hol β G) (hG0 : G ≠ 0) {g' : PowerSeries CC} (hg' : g' ≠ 0)
    (hh : Fin q → PowerSeries CC)
    (he : g' • (G • ThetaConnection T Y - (s * ∂ G) • Y - ((1 + PowerSeries.C x * s) * G) • Y) = W.mulVec hh) :
    ∃ w k, IsEig β T x w ∧ s • Y = (s * G) • w + W.mulVec k := by
  choose c hc hcW using fun j => sc_coord H hB (hW j)
  have hWc : ∀ k : Fin q → PowerSeries CC,
      W.mulVec k = ∑ i, (∑ j, k j * (PowerSeries.C (c j i) * es (a j - xs i))) • ws i := fun k => by
    rw [sc_mv]
    simp only [hcW, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  obtain ⟨N, hN, hNc⟩ := exists_left_inverse_along_classes₂ H c hc fun b hb => by
    have h1 := hWi (fun j => PowerSeries.C (b j) * es (-a j)) (by
      rw [hWc]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∀ j, PowerSeries.C (b j) * es (-a j) * (PowerSeries.C (c j i) * es (a j - xs i)) =
          PowerSeries.C (c j i * b j) * es (-xs i) := fun j => by
        rw [show -xs i = -a j + (a j - xs i) by ring, expSeries_add₅, map_mul]; ring
      simp only [this, ← Finset.sum_mul, ← map_sum, hb i, map_zero, zero_mul, zero_smul])
    funext j
    have h2 := (mul_eq_zero.1 (congrFun h1 j)).resolve_right (exp_series_ne_zero _)
    simpa using congrArg PowerSeries.constantCoeff h2
  obtain ⟨f, hf, hfe⟩ := exists_hol_coeff_X_smul_eq_sum H hB Y hY
  have hs : s ≠ 0 := PowerSeries.X_ne_zero
  let Lo : CC → PowerSeries CC → PowerSeries CC := fun y φ =>
    s * G * (s * ∂ φ + (1 + PowerSeries.C y * s) * φ) - s * ∂ (s * G) * φ - (1 + PowerSeries.C x * s) * (s * G) * φ
  have hL : ∀ {n : ℕ} {y : Fin n → CC} {u : Fin n → Fin R → PowerSeries CC}, (∀ i, IsEig β T (y i) (u i)) →
      ∀ φ : Fin n → PowerSeries CC, (s * G) • ThetaConnection T (∑ i, φ i • u i) - (s * ∂ (s * G)) • ∑ i, φ i • u i -
        ((1 + PowerSeries.C x * s) * (s * G)) • ∑ i, φ i • u i = ∑ i, Lo (y i) (φ i) • u i := fun hu φ => by
    rw [sc_comb hu]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul, Lo]
  have h1 : g' • ((s * G) • ThetaConnection T (s • Y) - (s * ∂ (s * G)) • (s • Y) - ((1 + PowerSeries.C x * s) * (s * G)) • (s • Y))
      = W.mulVec ((s * s) • hh) := by
    rw [Matrix.mulVec_smul, ← he]
    funext r
    simp only [Th_smul_leibniz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
      PowerSeries.derivative_X]
    ring
  have h2 := h1
  rw [hfe, hL hB.1.2.2.1, hWc, Finset.smul_sum] at h2
  simp only [smul_smul] at h2
  have h3 := congrFun (eigBasis_coeff_unique hB _ _ h2)
  let k : Fin q → PowerSeries CC := fun j => ∑ i, PowerSeries.C (N j i) * es (xs i - a j) * f i
  have hk : ∀ j, Hol β (k j) := fun j => hol_sum_of_closure H _ fun i => H.mul (hol_C_mul_exp H (hN j i)) (hf i)
  have h4 : ∀ j, g' * Lo (a j) (k j) = ((s * s) • hh) j := fun j => by
    have e1 : Lo (a j) (k j) = ∑ i, PowerSeries.C (N j i) * es (xs i - a j) * Lo (xs i) (f i) := by
      simp only [Lo, k, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize ∂ (s * G) = u
      simp only [Derivation.leibniz, smul_eq_mul, derivative_expSeries_eq, PowerSeries.derivative_C, map_sub]
      ring
    have e2 : ∀ i l, PowerSeries.C (N j i) * es (xs i - a j) *
        (((s * s) • hh) l * (PowerSeries.C (c l i) * es (a l - xs i))) =
        PowerSeries.C (N j i * c l i) * (es (a l - a j) * ((s * s) • hh) l) := fun i l => by
      rw [show a l - a j = xs i - a j + (a l - xs i) by ring, expSeries_add₅, map_mul]; ring
    rw [e1, Finset.mul_sum]
    simp only [mul_left_comm g', h3, Finset.mul_sum, e2]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, hNc, apply_ite PowerSeries.C, map_one, map_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self, expSeries_zero₅]
  have h5 := congrArg (fun u => g' • u) (hL hW k)
  simp only [← sc_mv] at h5
  rw [← Matrix.mulVec_smul W g', show (g' • fun j => Lo (a j) (k j)) = (s * s) • hh from funext h4, ← h1] at h5
  have h6 := smul_right_injective _ hg' h5
  obtain ⟨c', -, h7, h8⟩ := eigensection_key H hB x (s • Y - W.mulVec k) (s * G)
    (fun r => hol_sub_of_closure H (H.mul H.X (hY r)) (hol_mulVec_of_closure H (fun r j => (hW j).1 r) hk r)) (H.mul H.X hG)
    (mul_ne_zero hs hG0) (by
      rw [sc_Th_sub]
      funext r
      have := congrFun h6 r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination -this)
  exact ⟨_, k, h7, by rw [← h8, sub_add_cancel]⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
