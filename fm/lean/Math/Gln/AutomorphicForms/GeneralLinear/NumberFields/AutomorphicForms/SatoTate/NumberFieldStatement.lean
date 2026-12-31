import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.TransferStatement

namespace GeneralLinearForms.Link.ST
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def Exponents (K : Type) [Field K] [NumberField K] : Prop := ∀ (π : ModelCorollaries.Statement.CuspFormAnyRank K) l, GeneralLinearForms.ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.params l →
  (Spread π.params ↔ ∃ τ, ∃ z ∈ l τ, ∃ w ∈ l τ, z ≠ w)

def JoinLaw : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → ∀ (K : Type) [Field K] [NumberField K],
      WeakInduction ℚ K → WeakBaseChange ℚ K → AllRanks K ∧ Exponents K

def BestLaw : Prop := AdelicTransferComparison.Transfers → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → ∀ (K : Type) [Field K] [NumberField K], AllRanks K ∧ Exponents K

end GeneralLinearForms.Link.ST
