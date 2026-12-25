/-!
  # DualWitness.DiscreteLinearSystem
  Exact discrete linear systems and dual witness certificates for finite obstruction calculus.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.DualWitness

/-- Finite sum over `Fin n` of an integer-valued function. -/
def finSum : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Canonical integer dot product `<u, v> = sum_i u_i * v_i` on `Fin m -> Int`. -/
def dotProduct {m : Nat} (u v : Fin m -> Int) : Int :=
  finSum m (fun i => u i * v i)

/-- Weighted L1 norm `sum_i w_i * |r_i|` on `Fin m -> Int`. -/
def weightedL1 {m : Nat} (w : Fin m -> Nat) (r : Fin m -> Int) : Int :=
  finSum m (fun i => Int.ofNat (w i) * Int.ofNat (Int.natAbs (r i)))

/-- Abstract rational linear model for the coboundary matrix `M = delta_0 : Z^k -> Z^m`. -/
structure DiscreteLinearSystem (m k : Nat) where
  /-- Application of `M` to a gauge vector `gamma : Fin k -> Int`. -/
  applyM : (Fin k -> Int) -> (Fin m -> Int)
  /-- Curvature / defect vector `K` in `Z^m` (represented at common denominator scale). -/
  curvatureK : Fin m -> Int
  /-- Non-negative weights `w_i` on each 1-cell. -/
  weights : Fin m -> Nat

namespace DiscreteLinearSystem

/-- Residual cochain `R(gamma) = K - M * gamma` for a candidate gauge `gamma`. -/
def residual {m k : Nat} (sys : DiscreteLinearSystem m k) (gamma : Fin k -> Int) : Fin m -> Int :=
  fun i => sys.curvatureK i - sys.applyM gamma i

/-- Primal weighted L1 objective `||K - M * gamma||_{1, w}`. -/
def primalObjective {m k : Nat} (sys : DiscreteLinearSystem m k) (gamma : Fin k -> Int) : Int :=
  weightedL1 sys.weights (sys.residual gamma)

/-- Dual objective `<Y, K>`. -/
def dualObjective {m k : Nat} (sys : DiscreteLinearSystem m k) (Y : Fin m -> Int) : Int :=
  dotProduct Y sys.curvatureK

end DiscreteLinearSystem

/-- Certificate tuple containing optimal gauge `gammaStar`, dual witness `witnessY`, and residual `residualStar`
    for a concrete `DiscreteLinearSystem m k`. -/
structure DualWitnessCertificateCore {m k : Nat} (sys : DiscreteLinearSystem m k) where
  gammaStar : Fin k -> Int
  residualStar : Fin m -> Int
  witnessY : Fin m -> Int
  /-- Residual consistency: `residualStar = K - M * gammaStar`. -/
  residual_consistent : forall i : Fin m, residualStar i = sys.residual gammaStar i
  /-- Dual box feasibility: `|Y_i| <= w_i` for every index `i`. -/
  dual_box_feasible : forall i : Fin m, Int.natAbs (witnessY i) <= sys.weights i
  /-- Dual cocycle annihilation property: `<witnessY, M * gamma> = 0` for all `gamma`. -/
  is_cocycle : forall gamma : Fin k -> Int, dotProduct witnessY (sys.applyM gamma) = 0
  /-- Weak duality across all feasible gauge configurations `gamma : Fin k -> Int`. -/
  weak_duality : forall gamma : Fin k -> Int, sys.dualObjective witnessY <= sys.primalObjective gamma
  /-- Zero duality gap at the certified configuration: `primalObjective gammaStar = dualObjective witnessY`. -/
  zero_gap : sys.primalObjective gammaStar = sys.dualObjective witnessY

end ProjectionObstruction.DualWitness
