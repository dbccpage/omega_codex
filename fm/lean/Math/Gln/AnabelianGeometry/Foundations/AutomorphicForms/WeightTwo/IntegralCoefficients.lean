import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.OpenSubgroups.PointConditions
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.MatrixProducts
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.CommonIdempotent
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.InertPlace
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FourierExpansions
import Gln.AnabelianGeometry.Foundations.Valuations.Determinants.Statements

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

def IntegralCoeffFirstImplication : Prop := NN → PowerSeriesIdealStatement
def LocalDomainOfDimensionFormula : Prop := PowerSeriesDimensionFormula → LocalDomainStatement
def NNOf : Prop := PowerSeriesDimensionFormula → NN
def NrOf : Prop := N5 → PowerSeriesDimensionFormula → PowerSeriesIdealStatement₂
def IntegralCoeffFifthImplication : Prop := PowerSeriesDimensionFormula → NN → PowerSeriesIdealStatement₂ → PowerSeriesUniformConstant → Og → C1

end MarkedProTwoPresentation
end G
end PadicSections

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def ForAllUniversalLocalData (X : ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) (a y ν : ℕ)
    (Φ : Type) [Group Φ] [TopologicalSpace Φ], (MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → Φ) →
    (Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2) →
    (Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2) →
    (Fin y → Φ) → Finset (Fin (Module.finrank ℚ (Fx W))) → (Φ →* W ⧸ UnramifiedOffSetKernel W St) →
    (ℤ_[2] →+* WittVectorsCharTwo) → (Fin a → WittVectorsCharTwo) → (Fin #St → ℕ) →
    (Φ →* GL (Fin 2) (MarkedProTwoPresentation.R0 WittVectorsCharTwo a (Module.finrank ℚ (Fx W)) #St)) → Prop) : Prop :=
  ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) (a y ν : ℕ)
    (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → Φ)
    (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
    (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
    (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W)))) (π : Φ →* W ⧸ UnramifiedOffSetKernel W St)
    (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → W) (z : ℤ_[2] →+* WittVectorsCharTwo)
    (u : Fin #St → ValuationSubring (HE.Cl ℚ)),
    TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St → LocalDataAtPlaces W St ν x e q r I π g →
    (∀ v, pu W (u v) ∈ St ∧ IsFrobeniusAtValuationSubring W (g (MarkedProTwoPresentation.ph v)).1 (u v) ∧ HE.InertAt (g (MarkedProTwoPresentation.ta v)).1 (u v)) →
    ∀ ρ : Φ →* GL (Fin 2) (MarkedProTwoPresentation.R0 WittVectorsCharTwo a (Module.finrank ℚ (Fx W)) #St), MarkedProTwoPresentation.Un ρ →
      (∀ i, (ρ (x i) : MarkedProTwoPresentation.M2 (MarkedProTwoPresentation.R0 WittVectorsCharTwo a (Module.finrank ℚ (Fx W)) #St)) =
        1 + Matrix.of fun j l => MvPowerSeries.X (i, j, l)) →
      X W St a y ν Φ x e q r I π z (fun i => z (cyc (g (MarkedProTwoPresentation.fa i)).1))
        (fun v => Ideal.absNorm (pu W (u v))) ρ

def CharactersTrivialModMaximal : Prop := ForAllUniversalLocalData fun _ _ _ _ _ ν Φ _ _ x e q r I _ _ χ N _ =>
  (∀ i, χ i - 1 ∈ IsLocalRing.maximalIdeal WittVectorsCharTwo) ∧ (∀ v, Odd (N v)) ∧
    (∃ η : Φ →* WittVectorsCharTwoˣ, (∀ n : ℕ, IsOpen {f : Φ | ((η f : WittVectorsCharTwo) - 1) ∈ IsLocalRing.maximalIdeal WittVectorsCharTwo ^ n}) ∧
      (∀ i, (η (x (MarkedProTwoPresentation.fa i)) : WittVectorsCharTwo) = χ i) ∧ (∀ i, (η (x (MarkedProTwoPresentation.ci i)) : WittVectorsCharTwo) = -1) ∧
      (∀ v, (η (x (MarkedProTwoPresentation.ph v)) : WittVectorsCharTwo) = (N v : WittVectorsCharTwo)) ∧ (∀ v, (η (x (MarkedProTwoPresentation.ta v)) : WittVectorsCharTwo) = 1) ∧
      ∀ j, η (r j) = 1) ∧
    MarkedProTwoPresentation.LR (IsLocalRing.ResidueField WittVectorsCharTwo) e q r I ν

def ResiduallyTrivialRepIsPoint : Prop := ForAllUniversalLocalData fun W _ St a _ _ Φ _ _ x _ _ r _ π z χ N ρ =>
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra WittVectorsCharTwo O']
    [Module.Finite WittVectorsCharTwo O'] [CharZero O'] (r' : W →* GL (Fin 2) O'), MarkedProTwoPresentation.Un r' →
    (∀ w i j, ((r' w : Matrix (Fin 2) (Fin 2) O') - 1) i j ∈ IsLocalRing.maximalIdeal O') →
    Lc W ((algebraMap O' (FractionRing O')).comp ((algebraMap WittVectorsCharTwo O').comp z)) St
      ((Matrix.GeneralLinearGroup.map (algebraMap O' (FractionRing O'))).comp r') →
    ∃ ξ : MarkedProTwoPresentation.R0 WittVectorsCharTwo a (Module.finrank ℚ (Fx W)) #St →ₐ[WittVectorsCharTwo] O', MarkedProTwoPresentation.SatisfiesPointPremises x r χ N ρ ξ ∧
      ∀ (f : Φ) (w : W), π f = (w : W ⧸ UnramifiedOffSetKernel W St) →
        (ρ f : MarkedProTwoPresentation.M2 (MarkedProTwoPresentation.R0 WittVectorsCharTwo a (Module.finrank ℚ (Fx W)) #St)).map ξ = (r' w : Matrix (Fin 2) (Fin 2) O')

def IntegralModelOfRepresentations : Prop := ∃ z : ℤ_[2] →+* WittVectorsCharTwo, ∀ (W : Subgroup (HE.GK ℚ)), IsOpen (W : Set (HE.GK ℚ)) →
  ∀ (P : ℕ) (E : Fin P → IntermediateField ℚ_[2] (PadicAlgCl 2)) (r : ∀ p, W →* GL (Fin 2) (E p)),
    (∀ p, FiniteDimensional ℚ_[2] (E p)) → (∀ p, Continuous (r p)) →
    (∀ p g, ‖(((r p g : Matrix (Fin 2) (Fin 2) (E p)).trace - 2 : E p) : PadicAlgCl 2)‖ < 1 ∧
      ‖(((r p g : Matrix (Fin 2) (Fin 2) (E p)).det - 1 : E p) : PadicAlgCl 2)‖ < 1) →
    ∃ (E' : IntermediateField ℚ_[2] (PadicAlgCl 2)) (_ : FiniteDimensional ℚ_[2] E') (hE : ∀ p, E p ≤ E')
      (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra WittVectorsCharTwo O')
      (_ : Module.Finite WittVectorsCharTwo O') (_ : CharZero O') (ι : E' →+* FractionRing O')
      (h : Fin P → GL (Fin 2) (FractionRing O')) (r' : Fin P → (W →* GL (Fin 2) O')),
      (∀ c : ℤ_[2], ι (algebraMap ℚ_[2] E' (c : ℚ_[2])) =
        algebraMap O' (FractionRing O') (algebraMap WittVectorsCharTwo O' (z c))) ∧
      (∀ y : E', ‖(y : PadicAlgCl 2)‖ ≤ 1 ↔ ι y ∈ Set.range (algebraMap O' (FractionRing O'))) ∧
      ∀ p, MarkedProTwoPresentation.Un (r' p) ∧ ∀ w : W,
        (∀ i j, ((r' p w : Matrix (Fin 2) (Fin 2) O') - 1) i j ∈ IsLocalRing.maximalIdeal O') ∧
        (r' p w : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' (FractionRing O')) =
          (h p : Matrix (Fin 2) (Fin 2) (FractionRing O')) *
            ((r p w : Matrix (Fin 2) (Fin 2) (E p)).map fun y => ι (IntermediateField.inclusion (hE p) y)) *
            (((h p)⁻¹ : GL (Fin 2) (FractionRing O')) : Matrix (Fin 2) (Fin 2) (FractionRing O'))

def WittFractionCoeffsToIntegers : Prop := ∀ (ι : Type) (m : ℕ) (A : Fin m → ι → ℤ) (a : ι → ℤ) (c : Fin m → FractionRing WittVectorsCharTwo) (k : ℕ),
  (∀ ν, ∃ y : WittVectorsCharTwo, ∑ i, (A i ν : FractionRing WittVectorsCharTwo) * c i =
    (a ν : FractionRing WittVectorsCharTwo) + 2 ^ k * algebraMap WittVectorsCharTwo (FractionRing WittVectorsCharTwo) y) →
  ∃ (c' : Fin m → ℤ) (n : ℕ), ∀ ν, (2 : ℤ) ^ (k + n) ∣ ∑ i, A i ν * c' i - 2 ^ n * a ν

def CharactersTrivialOfWittVectorBase : Prop := WittVectorBaseProperties → CharactersTrivialModMaximal
def ResiduallyTrivialPointImplication : Prop := WittVectorBaseProperties → CharactersTrivialModMaximal → PresentationPointStatement → ResiduallyTrivialRepIsPoint
def IntegralModelImplication : Prop := WittVectorBaseProperties → CompactGroupTwoAdicStatement → IntegralModelOfRepresentations
def LmOf : Prop := WittVectorBaseProperties → WittFractionCoeffsToIntegers
def APOf2 : Prop :=
  N1 → UnramifiedTowerFamily.Q1 → MarkedProTwoPresentation.MarkingAndUniversalMatrices → MarkedProTwoPresentation.PointConditionStatement → MarkedProTwoPresentation.C1 → TwoAdicEmbeddingLevelStatement → WittVectorBaseProperties → Mx → ComplexSubfieldLevelStatement → CharactersTrivialModMaximal → ResiduallyTrivialRepIsPoint → IntegralModelOfRepresentations → WittFractionCoeffsToIntegers → TwoAdicRepresentationStatement
def PtOf : Prop := MarkedProTwoPresentation.PowerSeriesDimensionFormula → PresentationPointStatement
def IntegralCoeffRationalImplication : Prop := HilbertQuasimodularForms.Q1 → Mx → ComplexSubfieldLevelStatement
def IntegralCoeffNormBoundImplication : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → HilbertQuasimodularForms.ST → MD.ValuationDeterminants.NormLowerBoundAbsoluteValue → Mx → ComplexSubfieldLevelStatement → TwoAdicEmbeddingLevelStatement
def IntegralCoeffHermiteImplication : Prop := CharactersAndValuations.N3 → UnramifiedTowerFamily.Q1 → HermiteFrobeniusOpenSubgroup → TwoAdicTraceWeights.G1a → CharactersAndValuations.SymmetricFormModTwoProperty → CharactersAndValuations.TameInertiaQuotientCyclic → S0
def FixedFieldTwoAdicOfParts : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → N2 → S0 → LA → TwoAdicRepresentationStatement → HilbertQuasimodularForms.ModularFunctionMainTheorem → TwoAdicTraceWeights.FixedFieldTwoAdicHypothesis

end RealQuadraticModularity
end G
end PadicSections
