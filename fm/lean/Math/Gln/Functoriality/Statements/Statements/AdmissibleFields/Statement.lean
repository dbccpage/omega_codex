import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.Statements.Ramanujan.OneTemperedPlace
open NumberField NumberField.InfinitePlace.Completion RamanujanSelberg SolubleTowers
namespace AdmissibleField
def AdmKernel (K : Type) [Field K] [NumberField K] (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (ι : M →ₐ[K] AlgebraicClosure K),
    Admissible M ∧ ∀ σ, (∀ x, σ (ι x) = ι x) → ρ σ = 1
section
variable (K : Type) [Field K] [NumberField K]
def Transfers : Prop := ∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'], Admissible K' → C1 K K' ∧ BaseChangeExists K K'
def RamanujanSelbergLeSixOrEssSelfDualSeven : Prop := ∀ f : Form K, f.n ≤ 6 ∨ (f.n = 7 ∧ CyclicBaseChange.EssSelfDual f) → f.Tempered
def RamAlgSq : Prop := ∀ f : Form K, (∃ τ, CyclicBaseChange.AlgAt τ f.φ) ∨ (∃ v, CyclicBaseChange.SqInt v f.φ) → f.Tempered
def OneAny : Prop := ∀ f : Form K, CyclicBaseChange.IsHeckeEigenformAlmostEverywhere f.φ → (∃ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) ∨
  (∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f.φ) ∨ (∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f.φ) →
  f.Tempered
def Clauses : Prop := Transfers K ∧ RamanujanSelbergLeSixOrEssSelfDualSeven K ∧ TemperednessOfUnitarySupport K ∧ RamAlgSq K ∧ SymmetricPowerLifts K ∧ ArtinIf K (AdmKernel K)
end
def AllAdm (P : ∀ (K : Type) [Field K] [NumberField K], Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Admissible K → P K
def TransfersOverAdmissibleFields : Prop := AllAdm fun K _ _ => C2 K ∧ Clauses K
def WeakTransfersOverAdmissibleFields : Prop := AllAdm fun K _ _ => Tensor (maximalRealSubfield K) K ∧ Clauses K
def TensorProductOverCMFields : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K], C2 K
def OneTemperedPlaceSuffices : Prop := AllAdm fun K _ _ => OneAny K
end AdmissibleField
