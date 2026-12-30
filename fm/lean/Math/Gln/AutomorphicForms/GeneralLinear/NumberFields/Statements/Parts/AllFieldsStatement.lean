import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesisStatement

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def JoinAll : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → ∀ (K : Type) [Field K] [NumberField K],
      (WeakInduction ℚ K → WeakBaseChange ℚ K → (∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
        ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
          ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
      (AllWeakTransfers → EndsOver K ∧ LiftsAndGrandRiemann K ∧ ∀ (M : Type) [Field M] [NumberField M] [Algebra K M], C1 K M ∧ BaseChangeExists K M)

end GeneralLinearForms.Link
