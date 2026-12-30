import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.TransferStatement
import Gln.GaussianModel.Corollaries.Basic

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements ModelCorollaries.Statement

structure Corollaries (E : Type) [Field E] [NumberField E] : Prop where
  corollaryC : SatoTateLawCuspForms E
  corollaryD : WeakFunctoriality E
  group (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z) :
    LanglandsGroupTheory.Equipped L → LanglandsGroupTheory.IsAbsolute N → Nonempty (LanglandsGroupTheory.Labels N E) ∧ ∀ Λ : LanglandsGroupTheory.Labels N E, TheoremB Λ ∧ Lemma42 Λ ∧
      ∀ (k : ℕ) (π : Fin k → CuspFormAnyRank E) (M : Type) [Field M] [NumberField M] [Algebra E M] [IsGalois E M],
        (∃ φ : Λ.group →ₜ* LGroup π M, IsParameter φ) ∧ ∀ φ : Λ.group →ₜ* LGroup π M, IsParameter φ → Theorem51 φ ∧ Theorem53 φ
  claims : Equations E → Claims E

def JoinCorollaries : Prop :=
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → ∀ (K : Type) [Field K] [NumberField K],
      WeakInduction ℚ K → WeakBaseChange ℚ K → Corollaries K

def BestCorollaries : Prop := AdelicTransferComparison.Transfers → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
  FormsAsCovers.Statement.Complete Q → ∀ (K : Type) [Field K] [NumberField K], Corollaries K

end GeneralLinearForms.Link
