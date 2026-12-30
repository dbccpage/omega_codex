import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.ArithmeticFiniteness
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped Classical
namespace ArtinGalois.ArithmeticFiniteResolution
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)
def bdL {I : Type} : List I → (List I →₀ ℂ)
  | [] => 0
  | x :: s => Finsupp.single s 1 - (bdL s).mapDomain (x :: ·)
def FinRes (G : Type) [Group G] (q : ℕ) : Prop :=
  ∃ (T : Finset (List G)) (P h h' : List G → (List G →₀ ℂ)), h' [] = 0 ∧
    (∀ (γ : G) v, h' (v.map (γ * ·)) = (h' v).mapDomain (List.map (γ * ·))) ∧
    (∀ σ, ∀ u ∈ (P σ).support, ∃ γ : G, ∃ t ∈ T, u = t.map (γ * ·)) ∧
    ∀ σ : List G, σ.length = q + 1 →
      Finsupp.single σ 1 = P σ + Finsupp.linearCombination ℂ bdL (h σ) + Finsupp.linearCombination ℂ h' (bdL σ)
def ArithRes : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ (a : FiniteAdelicGeneralLinear₂ K N) (q : ℕ), FinRes (ArtinGalois.ArithmeticCohomologyFiniteness.Gam X.U a) q
def ArithResJ : Prop := ArithRes → ArtinGalois.ArithmeticCohomologyFiniteness.ArithFin
end ArtinGalois.ArithmeticFiniteResolution
