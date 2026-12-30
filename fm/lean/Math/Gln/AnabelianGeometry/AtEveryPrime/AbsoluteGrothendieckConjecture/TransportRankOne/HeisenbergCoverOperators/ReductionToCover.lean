import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ReductionToCover
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.ReductionStatements

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem levelOperators_of_coverOperators_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hHEI : HeisenbergInvariantCharacterCommutatorAtEveryPrime p) (hOps : heisenbergCoverOperatorsExistAtEveryPrime p) : EigenvalueShiftOperatorsExistAtEveryPrime p := by
  intro X M z hF hL k i0 l0 hlt
  obtain ⟨k', M', ψ, v, hk, hF', hV, hψ, hv, hinv, hq, hcomm⟩ := hHEI X M z hF hL k i0 l0 hlt
  have hle : M'.V ≤ M.V := fun w hw => ((hV w).1 hw).1
  obtain ⟨π, hπ⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.1 M' hle hF'
  obtain ⟨R, T, δ, C, C', hR, hdim⟩ := hOps X M z hF hL k i0 l0 hlt k' M' ψ v π hk hF' hV hψ hv hinv hq hcomm hπ
  exact ⟨k', M'.h, R, fun a => z.β (π a), T, δ, C, C', hk,
    ⟨fun a => beta_pull_lin_atEveryPrime z π a, fun a => beta_latticeMap_mem_FF_atEveryPrime z π a, fun a => pull_q_atEveryPrime z k' π hV hπ a, hR⟩,
    hdim⟩

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
