import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.ConvergentMatrices

namespace AbsoluteGrothendieck.W72.SplittingComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

theorem rank_inequality_main_step (hC : Core_Cut) {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
    {ι : Type} [Fintype ι] [DecidableEq ι] (r μ δ : ℝ) (l0 l1 : ι → CC) (G H E : Matrix ι ι (PowerSeries CC))
    (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hδ : 0 ≤ δ) (hδμ : δ < μ)
    (hb : ∀ i j, Conv r (G i j) ∧ Conv r (H i j) ∧ Bd r δ (E i j)) (hGH : G * H = 1)
    (he : ∀ i j, PowerSeries.derivative (R := CC) (G i j) + PowerSeries.C (l0 i) * G i j + (E * G) i j =
      G i j * PowerSeries.C (l1 j)) :
    ∃ Φ : Matrix ι ι CC, (∀ i j, ‖(Φ - 1) i j‖ ≤ δ / μ) ∧ ∀ i j,
      (Φ * G.map PowerSeries.constantCoeff) i j ≠ 0 → ‖l0 i - l1 j‖ ≤ μ := by
  classical
  obtain ⟨Φ, h1, h2⟩ := hC CC ι r μ δ l0 l1 G H E hr hrμ hδ hδμ hb (by convert hGH) he
  refine ⟨Φ, fun i j => by convert h1 i j, fun i j hne => ?_⟩
  by_contra hc
  apply hne
  have := h2 i j
  rw [if_neg hc] at this
  exact this

theorem finrank_span_columns_le_finrank_span_mul (hR : Rank_Cut) {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ℕ) (Y : Matrix (Fin R) ι CC) : ∃ κ : ℝ, 0 < κ ∧
    ∀ (Φ G H : Matrix ι ι CC), (∀ i j, ‖(Φ - 1) i j‖ ≤ κ) → G * H = 1 → ∀ S0 S1 : Finset ι,
      (∀ i j, (Φ * G) i j ≠ 0 → (i ∈ S0 ↔ j ∈ S1)) → S0.card = S1.card ∧
      Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ i ∈ S0, v = fun r => Y r i}) ≤
        Module.finrank CC (Submodule.span CC {v : Fin R → CC | ∃ j ∈ S1, v = fun r => (Y * G) r j}) := by
  classical
  obtain ⟨κ, hκ, h⟩ := hR CC ι R Y
  refine ⟨κ, hκ, fun Φ G H h1 h2 S0 S1 h3 => ?_⟩
  convert h Φ G H (fun i j => by convert h1 i j) (by convert h2) S0 S1 h3

end
end AbsoluteGrothendieck.W72.SplittingComparison
