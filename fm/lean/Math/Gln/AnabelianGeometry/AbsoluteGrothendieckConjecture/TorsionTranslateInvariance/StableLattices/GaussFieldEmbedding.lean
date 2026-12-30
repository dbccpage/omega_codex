import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_gaussField_isometric_embedding (hE : EmbeddingStatement p) {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') (ι : Fin g ↪ Fin g') :
    ∃ φ : G.CC →+* G'.CC, (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (G.io a) = G'.io a) ∧ ∀ j, φ (G.θ j) = G'.θ (ι j) := by
  classical
  let N : Matrix (Fin g') (Fin g) ℂ_[p] := Matrix.of fun l k => if l = ι k then 1 else 0
  have hN : ∀ l k, ‖N l k‖ ≤ 1 := fun l k => by
    by_cases h : l = ι k <;> simp [N, h]
  have hN' : ∀ k l, ‖N.transpose k l‖ ≤ 1 := fun k l => hN l k
  have hNN : N.transpose * N = 1 := by
    ext k k'
    simp [N, Matrix.mul_apply, Matrix.one_apply, ι.injective.eq_iff, eq_comm]
  obtain ⟨φ, hφn, hφio, hφθ, -⟩ := (hE g g' G G' 1 N N.transpose hN hN' hNN).1
  refine ⟨φ, hφn, fun a => by rw [hφio]; congr 1; exact one_smul _ a, fun j => ?_⟩
  rw [hφθ]
  simp [N, apply_ite]

end
end AbsoluteGrothendieck.W72.Sex
