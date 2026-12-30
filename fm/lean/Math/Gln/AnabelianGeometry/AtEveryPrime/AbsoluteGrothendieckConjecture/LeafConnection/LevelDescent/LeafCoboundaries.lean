import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LeafCoboundaries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LevelRings

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂AtEveryPrime p m) (a : Fin m → ℕ∞)

theorem specializedExponent_eq_sum_single_atEveryPrime : ∀ i x, zb a Z.β i x = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (x l)) * zb a Z.β i (Pi.single l 1) := fun i x => by
  refine Fin.cases (leafExponent_eq_sum_single_atEveryPrime Z 0 x) (fun i => ?_) i
  by_cases hi : a i = ⊤
  · simp [zb, hi]
  · simpa [zb, hi] using leafExponent_eq_sum_single_atEveryPrime Z i.succ x

theorem specializedExponent_add_atEveryPrime : ∀ i x y, zb a Z.β i (x + y) = zb a Z.β i x + zb a Z.β i y :=
  beta_add_of_lin Z.G.io (specializedExponent_eq_sum_single_atEveryPrime Z a)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
