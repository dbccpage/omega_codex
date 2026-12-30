import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.Main
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Main

namespace ArthurParameters.Spectator

theorem main (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] : Exists k :=
  have large : 2 * p < p ^ 3 := by have := hp.1.two_le; nlinarith [Nat.mul_le_mul this this]
  Surface.Power.exists_of_claim ⟨p, 3, _, rfl, large⟩ (Round.claim k p 3 _ (by have := hp.1.pos; omega))

end ArthurParameters.Spectator
