import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.PullbackFormsWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem restrict_mem_weightOneHom_atEveryPrime {X : CtxAtEveryPrime p} {V W : Subgroup X.F} (hle : W ≤ V) (f : X.F → ℂ_[p])
    (hf : (fun v : V => f v) ∈ HomsOfWeight₂ p X.ρ V 1) : (fun w : W => f w) ∈ HomsOfWeight₂ p X.ρ W 1 := by
  obtain ⟨H, hH, hH0, ⟨hc, hadd⟩, he⟩ := hf
  refine ⟨H, hH, hH0, ⟨?_, fun u v => hadd ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩, fun σ hσ u h => he σ hσ ⟨u, hle u.2⟩ (hle h)⟩
  exact hc.comp (continuous_subtype_val.subtype_mk (fun x : W => hle x.2))

theorem pullbackFormCoords_wt_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (c : Fin M.h → ℂ_[p]) (hc : M.FormHasWeight 1 c) : M'.FormHasWeight 1 (pullbackFormCoords π c) := by
  have h1 := restrict_mem_weightOneHom_atEveryPrime hle (fun y => form c (M.ab y)) hc
  have h2 : (fun v : M'.V => form (pullbackFormCoords π c) (M'.ab v)) = fun w : M'.V => form c (M.ab w) := by
    funext w
    rw [form_pullbackFormCoords, hπ w w.2]
  show (fun v : M'.V => form (pullbackFormCoords π c) (M'.ab v)) ∈ HomsOfWeight₂ p X.ρ M'.V 1
  rw [h2]
  exact h1

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
