import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralSteps
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import Gln.Functoriality.Statements.Statements.LocalLanglands.Conductors
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.DeligneLocalConstants
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf WD)
def IsArtinConductorExponent : Prop := AllL fun _ ε _ => ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : WD x n), WeilDeligneDictionary.IsCond V (weilDeligneArtinConductor ε V) ∧ WeilDeligneDictionary.cond V = weilDeligneArtinConductor ε V
def Cliff : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : WD x n) (Φ : x.W), n.Prime → V.Irr → LocalCorrespondence.LF.deg Φ = -1 →
  (∃ z : ℂ, (x.q : ℂ) ^ z ≠ 1 ∧ V.tr * LocalCorrespondence.LF.nrm z = V.tr) → ∃ (b : Module.Basis (ZMod n) ℂ (Fin n → ℂ)) (χ : x.W → ℂ),
    (∀ i w, LocalCorrespondence.LF.deg w = 0 → (V.ρ w).mulVec (b i) = χ ((Φ ^ i.val)⁻¹ * w * Φ ^ i.val) • b i) ∧
    ∀ w, LocalCorrespondence.LF.deg w = 0 → χ ((Φ ^ n)⁻¹ * w * Φ ^ n) = χ w
def EulBd : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ R : ℕ, ∃ c : ℝ, ∀ (f g : RamanujanSelberg.Form F) η η' Φ,
  IsNormalizedForm f → IsNormalizedForm g → f.n ≤ R → g.n ≤ R → IsRankinSelbergFamily r f g η → Dual η η' → IsGeometricFrobeniusFamily Φ → ∀ s : ℂ, 2 ≤ s.re →
  (∀ x, HasProd (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) x → ‖x‖ ≤ c) ∧
  (∀ x, HasProd (fun v => ((η'.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) x → ‖x‖ ≤ c)
def GamRat : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ R : ℕ, ∃ C : ℝ, ∀ σ ≥ (1 : ℝ), ∃ c : ℝ,
  ∀ (f g : RamanujanSelberg.Form F) η η', IsNormalizedForm f → IsNormalizedForm g → f.n ≤ R → g.n ≤ R → IsRankinSelbergFamily r f g η → Dual η η' →
  ‖epsilonInfinite η‖ = 1 ∧ ∀ s : ℂ, -σ ≤ s.re → s.re ≤ -1 →
    ‖invLFactorInfinite η s / invLFactorInfinite η' (1 - s)‖ ≤ c * (cond f * cond g * (2 + ‖s - 1‖)) ^ (C * σ)
def Core : Prop := ∀ A : ℝ, ∃ B c : ℝ, 0 < c ∧ ∀ (k : ℕ) (ρ : Fin k → ℂ) (b : ℕ → ℝ) (G : ℂ → ℂ) (N : ℕ) (M : ℝ),
  k ≤ 4 → 1 ≤ M → (∀ n, 0 ≤ b n) → 2 ≤ N → (N : ℝ) ≤ M → (∀ m, 1 ≤ b (N ^ m)) →
  (∀ j, (ρ j).re = 1 ∧ |(ρ j).im| ≤ M) → (∀ j l, ρ j = ρ l ∨ M⁻¹ ≤ ‖ρ j - ρ l‖) → Differentiable ℂ G →
  (∀ s : ℂ, -2 ≤ s.re → ‖G s‖ ≤ M * (2 + ‖s - 1‖) ^ A) →
  (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (b n : ℂ)) s ∧ G s = (∏ j, (s - ρ j)) * LSeries (fun n => (b n : ℂ)) s) →
  ∃ j, ∃ i < (Finset.univ.filter fun l => ρ l = ρ j).card, c * M ^ (-B) ≤ ‖iteratedDeriv i G (ρ j)‖
def Aux : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ R : ℕ, ∃ C : ℝ, ∀ σ ≥ (1 : ℝ), ∃ c : ℝ,
  ∀ (h : Fin 2 → RamanujanSelberg.Form F) (η : Fin 2 → Fin 2 → Fam F) (E : Fin 2 → Fin 2 → ℂ → ℂ) (t : ℝ),
  (∀ i, IsNormalizedForm (h i) ∧ (h i).n ≤ R) →
  (∀ i j, IsRankinSelbergFamily r (h i) (h j) (η i j) ∧ IsFin (η i j) (fun s => (s - 1) ^ δ (h i) (h j)) (E i j)) →
  ∃ (b : ℕ → ℝ) (H : ℂ → ℂ) (N : ℕ), (∀ n, 0 ≤ b n) ∧ 2 ≤ N ∧ (N : ℝ) ≤ c * (cond (h 0) * cond (h 1)) ^ C ∧
    (∀ m, 1 ≤ b (N ^ m)) ∧ Differentiable ℂ H ∧
    (∀ s : ℂ, 1 - σ ≤ s.re → ‖H s‖ ≤ c * (cond (h 0) * cond (h 1)) ^ (C * σ)) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (b n : ℂ)) s ∧
      (s - 1) ^ (δ (h 0) (h 0) + δ (h 1) (h 1)) * (s - 1 + t * I) ^ δ (h 0) (h 1) * (s - 1 - t * I) ^ δ (h 1) (h 0) *
        LSeries (fun n => (b n : ℂ)) s = H s * E 0 0 s * E 1 1 s * E 0 1 (s + t * I) * E 1 0 (s - t * I)
def Conj : Prop := AllL fun _ _ r => AllK fun F _ _ => ∀ (f g : RamanujanSelberg.Form F) η η' E E', IsNormalizedForm f → IsNormalizedForm g →
  IsRankinSelbergFamily r f g η → IsRankinSelbergFamily r g f η' → IsFin η (fun s => (s - 1) ^ δ f g) E → IsFin η' (fun s => (s - 1) ^ δ g f) E' →
  ∀ s, E' (starRingEnd ℂ s) = starRingEnd ℂ (E s)
def CAw : Prop := WeilDeligneDictionary.Conductors → LocalCorrespondence.LLC → IsArtinConductorExponent
def ConductorTensorOfArtin : Prop := IsArtinConductorExponent → TensorConductorInequality
def CCliff : Prop := Cliff
def CCondDeep : Prop := LocalCorrespondence.LLC → IsArtinConductorExponent → Cliff → TensorConductorInequality → CondDeep
def CCondEps : Prop := In → WeilDeligneDictionary.Conductors → IsArtinConductorExponent → LocalCorrespondence.LLC → LocalComponentsExistUnique₂ → CondEps ∧ Newform
def CLevCond : Prop := In → WeilDeligneDictionary.Conductors → IsArtinConductorExponent → LocalCorrespondence.LLC → LevCond
def CCompF : Prop := In → LocalCorrespondence.LLC → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FinitePlaceComparison → Cmp → LocalComponentsExistUnique₂
def ConductorDictionaryOfArtin : Prop := In → ArtinGalois.AutomorphicParameterComparison.FinitePlaceComparison → WeilDeligneDictionary.Conductors → IsArtinConductorExponent → LocalCorrespondence.LLC → ArtinGalois.AutomorphicParameterComparison.Lent → AutomorphicRepresentation.InfLink → Cmp → LocalComponentsExistUnique₂ → ConductorInfCharCompat
def FormOps : Prop := AllF fun F _ _ => ∀ f : RamanujanSelberg.Form F, Sph f.φ → (∃ g : RamanujanSelberg.Form F, Sph g.φ ∧ g.n = f.n ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (star (cuspFormDatum f))) ∧
  ∀ t : ℝ, ∃ g : RamanujanSelberg.Form F, Sph g.φ ∧ g.n = f.n ∧
    EqAtAlmostAllPlaces (cuspFormDatum g) fun v m => cuspFormDatum f v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (t * I * m)
def CFormOps : Prop := FormOps
def ComparisonToLocalLanglandsReduction : Prop := ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FinitePlaceComparison → In → LocalCorrespondence.LLC → Cmp → LocalComponentsExistUnique₂ → ConductorInfCharCompat → MuellerSpehBound
def RamanujanSupercuspidalOfComparison : Prop := In → LocalCorrespondence.LLC → Cmp → LocalComponentsExistUnique₂ → ConductorInfCharCompat → CaraianiRamanujanSupercuspidal
def RankinSelbergFiniteOfTwist : Prop := ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → LocalCorrespondence.LLC → Cmp → ArtinGalois.LocalGlobalCompatibilityInputs.SmallSum → FormOps → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → RankinSelbergFinitePart
def RankinSelbergFunEqOfTwist : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.RankinSelbergFamilyFunctionalEq → Cmp → FormOps → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → RankinSelbergFunctionalEq
def CEpsAbs : Prop := ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → IsArtinConductorExponent → LocalCorrespondence.LLC → Cmp → FormOps → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → EpsAbs
def StirlingEstimate : Prop := StirlingGammaRatioBound
def CEulBd : Prop := Tree → EulBd
def CGamRat : Prop := Tree → GamRat
def ReductionToDeligneLocalConstants : Prop := ArtinGalois.DeligneLocalConstants.Loc → IsArtinConductorExponent → Tree → TensorConductorInequality → EulBd → GamRat → EulerFactorUniformBound
def CCore : Prop := Core
def AuxiliaryOfFormOperations : Prop := In → Tree → FormOps → Aux
def ConjugationOfFormOperations : Prop := Tree → FormOps → Conj
def CBr : Prop := Tree → EulerFactorUniformBound → HarcosThornerConvexityBound → Aux → Conj → Core → Br
def AutomorphicFormClaimA : Prop := CuspidalSupportExists
def AutomorphicFormClaimBOfSatake : Prop := SatakeG → CuspidalExponentExists
def CModOf : Prop := In → ModOf
def AutomorphicFormReductionOne : Prop := In → FormOps → SatakeG → ModOf → CuspidalSupportExists → CuspidalExponentExists → EigenfunctionCuspidalSupportAlt
def AutomorphicFormReductionTwo : Prop := In → FormOps → Tree → SatakeG → ModOf → CuspidalSupportExists → CuspidalExponentExists → EigenfunctionFinitePlaceAlt
def AutomorphicFormReductionThree : Prop := In → FormOps → Tree → SatakeG → ModOf → CuspidalSupportExists → CuspidalExponentExists → EigenfunctionInfiniteCenterAlt
def GeneralisedEigenfunctionClaim : Prop := GE1
def HeckeSpectrumOfSatake : Prop := SpecThm → SatakeG → BilinearSpectralMeasure
def SpectralKernelClaim : Prop := Ker
def CAppr0 : Prop := ApproximateIdentityL2
def CKey : Prop := SpecThm → SatakeG → GE1 → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → Key
def CXMeas : Prop := In → IsobaricDataBorel
def ApproximationOfKernel : Prop := Ker → ApproximateIdentityL2 → Appr
def StableUnderDerivativesClaim : Prop := SpaceStableUnderDerivatives
def SpectralMeasureExistsReduction : Prop := BilinearSpectralMeasure → SpecThm → SatakeG → SpectralMeasureExists
def CStep1 : Prop := Key → EigenfunctionCuspidalSupportAlt → IsobaricDataBorel → BilinearSpectralMeasure → ApproximateIdentityL2 → Step1'
def CStep3P : Prop := In → Tree → SatakeG → Sieve → Step1' → Step3P'
def CStep3 : Prop := ApproximateIdentityL2 → BilinearSpectralMeasure → SpectralMeasureExists → IsobaricDataBorel → Step3P' → SpectralMeasureNoShiftsEmbedded
def FirstSpectralMeasureComparison : Prop := SpecThm → SatakeG → WhittakerSobolevInequality → BilinearSpectralMeasure → SpectralMeasureExists → Appr → SpectralMeasureNoShiftsEmbedded → SMa'
def SecondSpectralMeasureComparison : Prop := Tree → Key → EigenfunctionFinitePlaceAlt → IsobaricDataBorel → BilinearSpectralMeasure → ApproximateIdentityL2 → Appr → SpectralMeasureNoShiftsEmbedded → SMa' → SMb'
def ThirdSpectralMeasureComparison : Prop := Tree → Key → EigenfunctionInfiniteCenterAlt → IsobaricDataBorel → BilinearSpectralMeasure → ApproximateIdentityL2 → Appr → SpaceStableUnderDerivatives → SpectralMeasureNoShiftsEmbedded → SMa' → SMc'
end ArtinGalois.BaseChangeLemmaOfInputs
