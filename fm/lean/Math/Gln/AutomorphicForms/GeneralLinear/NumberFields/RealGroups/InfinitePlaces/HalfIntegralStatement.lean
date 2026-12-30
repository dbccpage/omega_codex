import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsStatement
import Gln.AutomorphicForms.GeneralLinear.Background.HalfIntegralExponents

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def EveryForm : Prop := HalfIntegralAtInfinity GaussianRationalField → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational

def CollectedConclusions : Prop :=
  ((Main.Laplace ∧ Main.Everywhere ℚ ∧ Main.SelbergClass ℚ ℚ) ∧ EndsOver GaussianRationalField ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → EndsOver K) ∧
    (PrimeSteps → ∀ (k : Type) [Field k] [NumberField k], LanglandsGroupStatements.Tower k → EndsOver k ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → C1 k K ∧ BaseChangeExists k K)) ∧
  (Lifts ℚ ∧ Lifts GaussianRationalField ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → Lifts K) ∧
    (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Group.IsSolvable Gal(K/ℚ) → Lifts K)) ∧
  (ZeroCharacter ∧ LeastEigenvalue) ∧
  (LiftsAndGrandRiemann ℚ ∧ LiftsAndGrandRiemann GaussianRationalField ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → LiftsAndGrandRiemann K) ∧
    (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K], (LanglandsGroupStatements.Tower K → Standard K) ∧ ∀ [IsGalois ℚ K], Group.IsSolvable Gal(K/ℚ) → LiftsAndGrandRiemann K)) ∧
  ∀ (K : Type) [Field K] [NumberField K],
    (WeakInduction ℚ K → WeakBaseChange ℚ K → (∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
      ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
        ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
    (AllWeakTransfers → EndsOver K ∧ LiftsAndGrandRiemann K ∧ ∀ (M : Type) [Field M] [NumberField M] [Algebra K M], C1 K M ∧ BaseChangeExists K M)

def AllFrom (p : Prop) : Prop := p → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → CollectedConclusions

theorem all_iff : All ↔ AllFrom FormsAsCovers.Summit.Tempered.KnownAtInfinity :=
  ⟨fun h a Q F b c d => ⟨h.1 a Q F b c d, h.2.1 a Q F b c d, h.2.2.1 a Q F b c d, h.2.2.2.1 a Q F b c d, h.2.2.2.2 a Q F b c d⟩,
    fun h => ⟨fun a Q F b c d => (h a Q F b c d).1, fun a Q F b c d => (h a Q F b c d).2.1, fun a Q F b c d => (h a Q F b c d).2.2.1,
      fun a Q F b c d => (h a Q F b c d).2.2.2.1, fun a Q F b c d => (h a Q F b c d).2.2.2.2⟩⟩

def WithoutList : Prop := EveryForm ∧ AllFrom (HalfIntegralAtInfinity GaussianRationalField ∧ WeakInduction ℚ GaussianRationalField) ∧ AllFrom (Main.Everywhere GaussianRationalField ∧ C1 ℚ GaussianRationalField) ∧ AllFrom TotallyRealFunctorialityTheorem

end GeneralLinearForms.Link
