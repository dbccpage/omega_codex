import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.RankInequality

namespace AbsoluteGrothendieck.W72.SplittingComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {ι : Type} [Fintype ι]
  [DecidableEq ι] {R : ℕ}

theorem rankInequality_post (hCore : Core_Cut) (r μ κ C c : ℝ) (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hC : 0 < C) (hc : 0 ≤ c)
    (hsm : C * c * C / r < μ) (hκc : C * c * C / r / μ ≤ κ) (S : Matrix (Fin R) ι CC)
    (W0 W1 A10 A20 A11 A21 T0 T1 F : Matrix ι ι (PowerSeries CC)) (La0 La1 l0 l1 : ι → CC)
    (hκ : ∀ (Φ G H : Matrix ι ι CC), (∀ i j, ‖(Φ - 1) i j‖ ≤ κ) → G * H = 1 → ∀ S0 S1 : Finset ι,
      (∀ i j, (Φ * G) i j ≠ 0 → (i ∈ S0 ↔ j ∈ S1)) → S0.card = S1.card ∧
      Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i ∈ S0,
        v = fun u => (S * W0.map PowerSeries.constantCoeff) u i}) ≤
      Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ j ∈ S1,
        v = fun u => (S * W0.map PowerSeries.constantCoeff * G) u j}))
    (mW0 : EntriesConvergeOn r W0) (mW1 : EntriesConvergeOn r W1) (mA10 : EntriesConvergeOn r A10) (mA20 : EntriesConvergeOn r A20) (mA11 : EntriesConvergeOn r A11) (mA21 : EntriesConvergeOn r A21)
    (mF : EntriesConvergeOn r F)
    (hT0 : T0 = W0 * A10) (hS0 : (PowerSeries.X : PowerSeries CC) • (1 : Matrix ι ι (PowerSeries CC)) = W0 * A20)
    (hT1 : T1 = W1 * A11) (hS1 : (PowerSeries.X : PowerSeries CC) • (1 : Matrix ι ι (PowerSeries CC)) = W1 * A21)
    (hF : T1 = T0 + (PowerSeries.X : PowerSeries CC) • F)
    (he0 : cmEig W0 T0 La0 l0) (he1 : cmEig W1 T1 La1 l1)
    (hbA : ∀ k l, Bd r C (A20 k l)) (hbW : ∀ k l, Bd r C (W0 k l)) (hbF : ∀ k l, Bd r c (F k l))
    (hbL : ∀ k, ‖La1 k - La0 k‖ ≤ c) (S0 S1 : Finset ι) (hS : ∀ i j, ‖l0 i - l1 j‖ ≤ μ → (i ∈ S0 ↔ j ∈ S1)) :
    S0.card = S1.card ∧
      Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i ∈ S0,
        v = fun u => (S * W0.map PowerSeries.constantCoeff) u i}) ≤
      Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ j ∈ S1,
        v = fun u => (S * W1.map PowerSeries.constantCoeff) u j}) := by
  set G := A10 * W1 + A20 * (F * W1 + entrywiseDerivative W1 + constDiagonalMatrix La1 * W1 - W1 * constDiagonalMatrix l1) with hG
  set H := A11 * W0 + A21 * (-(F * W0) + entrywiseDerivative W0 + constDiagonalMatrix La0 * W0 - W0 * constDiagonalMatrix l0) with hH
  set E := (G * constDiagonalMatrix l1 - constDiagonalMatrix l0 * G - entrywiseDerivative G) * H with hE
  obtain ⟨h1, h2, h3, h4, h5⟩ := cm_mat W0 W1 A10 A20 A11 A21 T0 T1 F G H E La0 La1 l0 l1 hT0 hS0 hT1 hS1 hF
    he0 he1 hG hH hE
  have r0 := hr.le
  have mG : EntriesConvergeOn r G := entriesConvergeOn_add r0 (entriesConvergeOn_mul r0 mA10 mW1) (entriesConvergeOn_mul r0 mA20 (entriesConvergeOn_sub r0 (entriesConvergeOn_add r0 (entriesConvergeOn_add r0
    (entriesConvergeOn_mul r0 mF mW1) (entriesConvergeOn_entrywiseDerivative hr mW1)) (entriesConvergeOn_mul r0 (MC_constDiagonalMatrix _) mW1)) (entriesConvergeOn_mul r0 mW1 (MC_constDiagonalMatrix _))))
  have mH : EntriesConvergeOn r H := entriesConvergeOn_add r0 (entriesConvergeOn_mul r0 mA11 mW0) (entriesConvergeOn_mul r0 mA21 (entriesConvergeOn_sub r0 (entriesConvergeOn_add r0 (entriesConvergeOn_add r0
    (entriesConvergeOn_neg (entriesConvergeOn_mul r0 mF mW0)) (entriesConvergeOn_entrywiseDerivative hr mW0)) (entriesConvergeOn_mul r0 (MC_constDiagonalMatrix _) mW0)) (entriesConvergeOn_mul r0 mW0 (MC_constDiagonalMatrix _))))
  have bFt : ∀ k l, Bd r c ((F + constDiagonalMatrix (La1 - La0)) k l) := fun k l =>
    bd_add r0 (hbF k l) (bd_constDiagonalMatrix hc _ (fun k => by simpa using hbL k) k l)
  have bE : ∀ k l, Bd r (C * c * C / r) (E k l) := fun k l => by
    refine bd_divX hr ?_
    have := congrFun (congrFun h5 k) l
    rw [Matrix.smul_apply, smul_eq_mul] at this
    rw [this]
    exact bd_matrix_mul r0 (mul_nonneg hC.le hc) hC.le (bd_matrix_mul r0 hC.le hc hbA bFt) hbW k l
  obtain ⟨Φ, hΦ1, hΦ2⟩ := rank_inequality_main_step hCore r μ (C * c * C / r) l0 l1 G H E hr hrμ (by positivity) hsm
    (fun i j => ⟨mG i j, mH i j, bE i j⟩) h3 (fun i j => by
      have := congrFun (congrFun h4 i) j
      rw [this]
      simp only [Matrix.sub_apply, constDiagonalMatrix, entrywiseDerivative, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
      ring)
  have hm : (S * W0.map PowerSeries.constantCoeff) * G.map PowerSeries.constantCoeff =
      S * W1.map PowerSeries.constantCoeff := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← h1]
  rw [← hm]
  refine hκ Φ (G.map PowerSeries.constantCoeff) (H.map PowerSeries.constantCoeff)
    (fun i j => (hΦ1 i j).trans hκc) ?_ S0 S1 (fun i j hne => hS i j (hΦ2 i j hne))
  rw [← Matrix.map_mul, h3, Matrix.map_one _ (map_zero _) (map_one _)]

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
