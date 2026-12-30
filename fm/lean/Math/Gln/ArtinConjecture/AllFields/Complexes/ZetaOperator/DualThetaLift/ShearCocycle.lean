import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.ProductFormula
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable (κ : X.KroneckerData R) [NeZero n]

theorem bigKer_eq {x : ShearedFramedSubspace n K} {r U} (h : Allowed (x :: r.map Prod.snd)) (t : Kron.IsTest .univ U) : bigKer κ r U = kerAt κ x.2 x.1.τ r U := BlockSchwartzKernel.bigKer_eq κ h t

theorem isCocycle_bigKer : ((big n R X).site X).IsCocycle (deg K * n * (n + 1)) (bigKer κ) := BlockSchwartzKernel.isCocycle_bigKer κ

theorem isCocycle_rowCap : ((small n R X).sys X S).IsCocycle ((flat n R X).sys X S) (small n R X).q (·.1, ()) (deg K * n) (rowCap S κ) := BlockSchwartzKernel.isCocycle_rowCap κ

variable (n W) in
theorem bigKer_prod : ∃ (u : ℤˣ) (b : _), ((small n R X).site X).IsCochain b ∧
    ∀ r : List (FlagBorelPoint n K (FramedSubspacePoint n K)), (small n R X).allowed (r.map Prod.snd) → ∀ F : MatrixRowPair n K → W, IsSch .univ F → integ (bigKer κ (r.map up)) F =
      (u : ℤ) • (integ (kernel κ n n ((r.take (dimX K n + 1)).map (pairUp ·.1))) fun y => integ (κ.c _ ((r.drop (dimX K n)).map rowVertex)) fun w => F (y, w)) +
        cob (fun t => integ (b t) F) r := BlockSchwartzKernel.bigKer_prod κ

end ArtinAllFields.Zeta.DualThetaLift
