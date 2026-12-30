import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

open Filter

namespace GeneralLinearForms.Link

def Realised (Q : AutomorphicGLn.Statement.RationalCuspForms) : Prop :=
  ∀ π : Q.Form, ∃ n ≥ 1, ∃ f : FormsOfAllRanks.Statement.Eigenform n ℚ,
    ∀ᶠ p : Weights.Statement.Place ℚ in cofinite, Q.α π (Weights.Statement.ResidueFieldSize p) = FormsAsCovers.Statement.params f p

def RationalFieldConclusions : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → Realised Q →
      Main.Laplace ∧ Main.Everywhere ℚ ∧ Main.SelbergClass ℚ ℚ

end GeneralLinearForms.Link
