import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.LiftStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesisStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def JoinZeros : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) →
      LiftsAndGrandRiemann ℚ ∧ LiftsAndGrandRiemann GaussianRationalField ∧
      (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → LiftsAndGrandRiemann K) ∧
      (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K], (LanglandsGroupStatements.Tower K → Standard K) ∧ ∀ [IsGalois ℚ K], Group.IsSolvable Gal(K/ℚ) → LiftsAndGrandRiemann K)

def All : Prop := TowerConclusionsOfRationalPremises ∧ JoinLifts ∧ JoinArtin ∧ JoinZeros ∧ JoinAll

end GeneralLinearForms.Link
