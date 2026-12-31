import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.Towers

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def TowerConclusionsOfRationalPremises : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) →
      (Main.Laplace ∧ Main.Everywhere ℚ ∧ Main.SelbergClass ℚ ℚ) ∧ EndsOver GaussianRationalField ∧
      (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → EndsOver K) ∧
      (PrimeSteps → ∀ (k : Type) [Field k] [NumberField k], Tower k → EndsOver k ∧
        ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → C1 k K ∧ BaseChangeExists k K)

end GeneralLinearForms.Link
