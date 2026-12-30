import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.DifferentialCommutation.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.EquivariantMapCommutes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.DifferentialCommutation.ActionCommutesDifferential

namespace AbsoluteGrothendieck.ConstantClassPlane.DifferentialCommutation
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

theorem action_commutes_deriv_atEveryPrime (p : ℕ) [Fact p.Prime] : Dth_Cut_atEveryPrime p := by
  intro _ X M z s t u hl r
  have hp : 2 ≤ p := by
    have h1 := X.hyp.1.1
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have h := W71.Sn.equivariant_map_commutes_with_theta_atEveryPrime hp M.d M.e M.R s.act s.c s.up s.U M.T ⟨s.ht, s.H0, s.H1, s.n1, s.c', s.gal, s.sen⟩
    s.act.G (fun r => th p (s.δ r) - 1) s.act.G_open (fun σ hσ r => actionCommutesWithDifferential_holds_atEveryPrime p X M z s σ hσ r) t u hl r
  simp only [map_sub, map_one] at h
  rw [← h]
  simp [senDerivation₂]

end

end AbsoluteGrothendieck.ConstantClassPlane.DifferentialCommutation
