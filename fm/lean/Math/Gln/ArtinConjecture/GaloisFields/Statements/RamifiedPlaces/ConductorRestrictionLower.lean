import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.SumOfCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.TotallyComplexFields
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.InertialTypeConductor
open ArtinGalois.DeepPlaceCyclicExtension ArtinGalois.SupportRestrictionCharacters

def FiniteInertialTypesBoundedCond : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x y₀ : LocalCorrespondence.LF) (j₀ : LocalCorrespondence.Ext x y₀) (n c : ℕ),
  ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (i : LocalCorrespondence.Ext y₀ y), Compat j₀ i j ∧ NormalExt j ∧
    ∀ σ : LocalCorrespondence.Irr x n, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (r x n σ) ≤ c → ∃ V : LocalCorrespondence.WD y n, LocalCorrespondence.WD.IsRes j (r x n σ) V ∧ IsSumOfCharacters V

def CondResLow : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (y z : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext y z),
  ∃ C : ℕ, ∀ (χ : LocalCorrespondence.WD y 1) (ϖ : y.Kˣ) (e : ℕ), RamanujanSelberg.Unif y.v ϖ →
    (∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1) →
    ∀ χ' : LocalCorrespondence.WD z 1, LocalCorrespondence.WD.IsRes j χ χ' → e ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε χ' + C

def TopSuppR2 : Prop := SupportRestrictsAtFinitePlaces → Step2c → ArtinGalois.BoundedStepLemmas.StepCond → FiniteInertialTypesBoundedCond → CondResLow → ArtinGalois.BoundedStepLemmas.TopSupp
end ArtinGalois.InertialTypeConductor
