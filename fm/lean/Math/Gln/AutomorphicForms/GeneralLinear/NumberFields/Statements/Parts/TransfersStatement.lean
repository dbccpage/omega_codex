import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.ArtinStatement
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Statement

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def ConsequencesOfTransfers : Prop := AdelicTransferComparison.Transfers → Main.Laplace ∧ ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K ∧ Main.SelbergClass ℚ K ∧ Standard K ∧
  (Lifts K → Grand K) ∧ ∀ (M : Type) [Field M] [NumberField M] [Algebra K M], C1 K M ∧ BaseChangeExists K M

def ConsequencesOfTransfersAndLists : Prop := AdelicTransferComparison.Transfers →
  FormsAsCovers.Summit.Tempered.KnownAtInfinity → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F →
    FormsAsCovers.Statement.Complete Q → FormsAsCovers.Statement.BaseChange (CyclotomicField 4 ℚ) → ∀ (K : Type) [Field K] [NumberField K],
      (∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
      (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
      EndsOver K ∧ LiftsAndGrandRiemann K ∧ (∀ (M : Type) [Field M] [NumberField M] [Algebra K M], C1 K M ∧ BaseChangeExists K M) ∧
      (FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) ∧ LiftsAtInfinity K ∧ ArtinIrreducible K ∧ ArtinEverywhere K

end GeneralLinearForms.Link
