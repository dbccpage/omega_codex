import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.DivisionAndCells
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrderOneVanishing.LocalConstruction

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def LineAddPowLattice {h : ℕ} (v : Lat p (Fin h)) (n : ℕ) : Set (Lat p (Fin h)) :=
  {x | ∃ (u : ℤ_[p]) (w : Lat p (Fin h)), x = u • v + (p : ℤ_[p]) ^ n • w}

def LineLatticeParametrization : Prop :=
  ∀ (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))) (v : Lat p (Fin h)) (n : ℕ), 1 ≤ n →
    Prim p v →
    ∃ (P : Lat p (Fin h) →ₗ[ℤ_[p]] Lat p (Fin h)) (R : Lat p (Fin h) → Lat p (Fin h))
      (ΦY : Module.End ℤ_[p] (Lat p (Fin h))),
      (∀ y, P y ∈ LineAddPowLattice p v n) ∧ (∀ y, R (P y) = y) ∧ (∀ x ∈ LineAddPowLattice p v n, P (R x) = x) ∧
      (∀ x ∈ LineAddPowLattice p v n, ∀ x' ∈ LineAddPowLattice p v n, R (x + x') = R x + R x') ∧
      ContinuousOn R (LineAddPowLattice p v n) ∧
      (∀ x, x ∈ LineAddPowLattice p v n ↔ (One p 2 L ^ p ^ n) x ∈ LineAddPowLattice p v n) ∧
      (∀ y, P (ΦY y) = (One p 2 L ^ p ^ n) (P y)) ∧
      (∀ y i, ‖ΦY y i - y i‖ ≤ (p : ℝ) ^ (-2 : ℤ))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
