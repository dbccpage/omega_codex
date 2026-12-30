import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.UnitaryProductLifts

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def ExactLifts (k : Type) [Field k] [NumberField k] : Prop := ∀ (s : ℕ) (f : Fin s → Form k), (∀ i, Eigen (f i)) →
  (∀ v, (∀ i, ∃ a, Sat v (f i).φ a) → ∃ U, SatAt f v U) ∧
  ∀ (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m), ∃ Y : RealIsobaricSum k, Y.rank = m ∧ Y.Unitary ∧ ∀ v, LiftAt f r Y v

def JoinExact : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) →
      ExactLifts ℚ ∧ ExactLifts GaussianRationalField ∧
      (∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], WeakInduction ℚ K → WeakBaseChange ℚ K → ExactLifts K) ∧
      (PrimeSteps → ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Group.IsSolvable Gal(K/ℚ) → ExactLifts K) ∧
      (AllWeakTransfers → ∀ (K : Type) [Field K] [NumberField K], ExactLifts K)

end GeneralLinearForms.Link
