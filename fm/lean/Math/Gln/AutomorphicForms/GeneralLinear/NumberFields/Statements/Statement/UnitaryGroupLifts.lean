import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Statement.RationalField
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.UnitaryProductLifts

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def JoinLift : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → Realised Q →
      Lifts ℚ ∧ Lifts GaussianRationalField ∧
      (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → Lifts K) ∧
      (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Group.IsSolvable Gal(K/ℚ) → Lifts K)

end GeneralLinearForms.Link
