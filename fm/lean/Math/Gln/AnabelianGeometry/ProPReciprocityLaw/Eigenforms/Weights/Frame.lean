import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.NodesAndBigMonodromy
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.StatementPart02

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
open Filter Topology AnabelianReciprocityLaw

variable (p g : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Extension K)

structure Marked where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  [algebra : Algebra k (AlgebraicClosure K)]
  [isAlgClosure : IsAlgClosure k (AlgebraicClosure K)]
  R : OpenSubgroup X.E
  [profinite : ProPGrothendieck.MeasureValuedCocycles.Pf R]
  M : ProPGrothendieck.CuspidalExtension.Mx (ProPGrothendieck.MeasureValuedCocycles.cy p k (AlgebraicClosure K)) g 0 X.Δ R
  j_apply : ∀ y, (M.j y).1 = y.1
  π_apply : ∀ e y, M.π e y = X.proj e.1 y
  weights : ∀ ι, ProPGrothendieck.MotivicMarkedExtensions.G.TripodAuxCondition M ι

structure Frame : Prop where
  odd : p ≠ 2
  surface : ProPGrothendieck.MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p X.Δ
  generators : ∃ a b : Fin g → X.Δ, ProPGrothendieck.IsProPSurfaceGroup p a b
  weights : ProPGrothendieck.MonodromyTensorLemmas.E.HasWeightsZeroOne₃ p X.Δ.subtype X.proj
  norms : ProPGrothendieck.MonodromyTensorLemmas.Kw p (MulAut.conjNormal : X.E →* MulAut X.Δ)
  cyclotomic : ∀ a b : Fin g → X.Δ, ProPGrothendieck.IsProPSurfaceGroup p a b → ∃ μ, ProPGrothendieck.MotivicMarkedExtensions.T1.K.ActsOnSecondHomologyBy₃ μ X.Δ.subtype X.proj a b ∧
    ∀ᶠ σ in 𝓝 1, μ σ = ProPGrothendieck.MeasureValuedCocycles.cy p K (AlgebraicClosure K) σ
  marked : Nonempty (Marked p g X)

def WeilIsFramed : Prop :=
  ∀ (g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), IsWeil p g X → Frame p g X

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Weights
