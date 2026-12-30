import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModuleHypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs
def PrincipalSeriesEigenspaceNeZero : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n i c : ℕ) (σ : LocalCorrespondence.Irr x n),
  σ.Generic → i ≤ n → 1 ≤ c → ∀ (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ), IsChi c ϖ χ →
  ∀ (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ), IsPair χ i A B → SuppAB a r σ i A B → (r x n σ).N = 0 →
    JacquetGenEigenspace σ ϖ χ i A B ≠ ⊥
def EigenspaceNeZeroOfJacquet : Prop := JacCut → JacComm → DecEx → WeilRepCompletelyReducible → PrincipalSeriesEigenspaceNeZero
def OrdinaryLineOfNonvanishing : Prop := L4 → PrincipalSeriesEigenspaceNeZero → InvertiblePartIsoJacquet → OrdinaryEigenspaceLine
end ArtinGalois.ParahoricJacquetModule
