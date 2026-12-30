import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCovers
import Gln.GaussianModel.FiniteCovers.Rigidity.IsolationHypotheses

namespace FiniteCoverTheory.Statement

def Covers.Purity : Prop := Always fun Z N _ => ∀ (Λ : Local Z) (R : Rep Z), (∀ p, LanglandsGroupTheory.IsFrobenius N p (Λ.cls p)) → R.IsReal →
  R.IsRational Λ → R.IsIntegral Λ → R.IsBounded Λ → R.NotIsolated Λ → R.IsPure Λ

end FiniteCoverTheory.Statement
