import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorRestrictionLower
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGalois.InertialFinitenessGaloisExt

def InertFin : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n c : ℕ),
  ∃ L : IntermediateField x.K x.Kb, FiniteDimensional x.K L ∧
    ∀ σ : LocalCorrespondence.Irr x n, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (r x n σ) ≤ c → ∀ w : x.W, LocalCorrespondence.LF.deg w = 0 → (∀ z ∈ L, w.1.1 z = z) →
      (r x n σ).ρ w = 1

def GalExt : Prop := ∀ (x y₀ : LocalCorrespondence.LF) (j₀ : LocalCorrespondence.Ext x y₀) (L : IntermediateField x.K x.Kb), FiniteDimensional x.K L →
  ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (i : LocalCorrespondence.Ext y₀ y), ArtinGalois.DeepPlaceCyclicExtension.Compat j₀ i j ∧ ArtinGalois.DeepPlaceCyclicExtension.NormalExt j ∧
    ∀ (w' : y.W) (w : x.W), j.Im w' w → ∀ z ∈ L, w.1.1 z = z

def FiniteInertialTypesOfGaloisExt : Prop := InertFin → GalExt → ArtinGalois.InertialTypeConductor.FiniteInertialTypesBoundedCond
end ArtinGalois.InertialFinitenessGaloisExt
