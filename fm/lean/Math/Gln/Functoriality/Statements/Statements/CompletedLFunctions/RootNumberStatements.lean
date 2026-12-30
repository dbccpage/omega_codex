import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.PolesConductorsRootNumbers
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
open NumberField IsDedekindDomain Complex Filter Matrix
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open CharactersWithLocalConditions (Fld Gal)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP parameterDim Unr)
open AdmissibleField.In (atEm IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
open AutomorphicRepComparison (famC FamPar IsArtinFamily IsTemperedFamily AdmissibleModelClauses AutomorphicHypotheses)
open WeilDeligneDictionary (ForAllNumberFieldModels IsGaloisRepTransport)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
section
variable {k : Fld} [NumberField k]
def HasCharacterIndependentEpsilon (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop := ∀ c, (∀ᶠ v in cofinite, eF c φ v = 1) ∧ eG c φ = eG 1 φ
def HasMeromorphicFunctionalEquation (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop := ∃ f g P Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ P ∧
  Differentiable ℂ Q ∧ EuI 1 φ P f ∧ EuI 1 (dualF φ) Q g ∧
  (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → f s ≠ 0 ∧ g s ≠ 0 ∧ P s ≠ 0 ∧ Q s ≠ 0) ∧ HasCharacterIndependentEpsilon φ ∧
  ∀ s, f s * Q (1 - s) * LI (dualF φ) (1 - s) = eG 1 φ s * (g (1 - s) * P s) * LI φ s
def Herm (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop := (∀ v, (φ.fin v).map (fun a => (a.1, -a.2)) = φ.fin v) ∧
  (∀ w, (φ.re w).map (fun a => (a.1, -a.2)) = φ.re w) ∧ ∀ w, (φ.co w).map (fun a => (a.1, -conj a.2)) = φ.co w
end
def upC {f k : Fld} (h : f ≤ k) (c : fˣ) : kˣ := Units.map (incl h).toMonoidHom c
def HermitianFamilyProperties : Prop := AllK fun k _ => (∀ n (π : Cusp k (Fin n)), 0 < n → π.Unitary → Herm (famC π)) ∧
  (∀ φ ψ : TotallyRealAndCMFunctoriality.Fam k, Herm φ → Herm ψ → Herm (tenF φ ψ)) ∧
  (∀ (ι : Type) [Fintype ι] (φ : ι → TotallyRealAndCMFunctoriality.Fam k), (∀ i, Herm (φ i)) → Herm (familySum φ)) ∧ ∀ φ : TotallyRealAndCMFunctoriality.Fam k, IsTemperedFamily φ → Herm φ
def HermitianFamilyReduction : Prop := SupercuspidalCorrespondenceExists → HermitianFamilyProperties
def RootNumberUnitNorm : Prop := AllK fun k _ => ∀ φ : TotallyRealAndCMFunctoriality.Fam k, Herm φ → (∃ T, HasFunctionalEquationWithPoles φ T) ∨ HasMeromorphicFunctionalEquation φ → ‖eG 1 φ (1 / 2)‖ = 1
def UnitI : Prop := Shape → InfiniteLFactorGammaRealProduct → RootNumberUnitNorm
def ConductorComparison : Prop := ForallLocalLanglands fun ε _ => ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (χ : Fam K n) χ₀, FamPar σ χ χ₀ →
  (∀ A : Aux K, (∀ᶠ v in cofinite, eF (cOf σ A) χ₀ v = 1) →
    (∀ᶠ v in cofinite, epsAt ε A χ v = 1) ∧ globalEpsilon ε A χ = eG (cOf σ A) χ₀) ∧
  (HasCharacterIndependentEpsilon χ₀ → ‖eG 1 χ₀ (1 / 2)‖ = 1 → Root ε χ ∧ ∀ A s, globalEpsilon ε A χ s = eG 1 χ₀ (1 / 2) * (globalConductorNorm χ : ℂ) ^ (1 / 2 - s))
def ConductorComparisonReduction : Prop := SupercuspidalCorrespondenceExists → AdditiveCharacterUniqueness → PsiE → DFc → DIc → ConductorComparison
def RootNumberReduction : Prop := AutomorphicHypotheses → DuD → IsobaricSumPairProperties → DDc → HermitianFamilyProperties → RootNumberUnitNorm → ConductorComparison →
  ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], RootNumber F ε rec
def EpsilonInductivityDegreeZero : Prop := ForallNumberFieldPairs fun f k _ _ h => ∀ (o φ : TotallyRealAndCMFunctoriality.Fam k) (i ψ : TotallyRealAndCMFunctoriality.Fam f) (n : ℕ) (c : fˣ), IsOne o → IndFin h o i → IndInf h o i →
  (∀ w, parameterDim (φ.fin w) = n) → (∀ t, (atEm φ t).card = n) → (∀ᶠ w in cofinite, Unr (φ.fin w)) → IndFin h φ ψ → IndInf h φ ψ →
  (∀ᶠ v in cofinite, eF c ψ v = 1) ∧ (∀ᶠ w in cofinite, eF (upC h c) φ w = 1) ∧ (∀ s, eG (upC h c) o s ≠ 0 ∧ eG c i s ≠ 0) ∧
    ∀ s, eG c ψ s * eG (upC h c) o s ^ n = eG c i s ^ n * eG (upC h c) φ s
def BrF : Prop := SupercuspidalCorrespondenceExists → AllK fun k _ => ∀ N (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (φ o : TotallyRealAndCMFunctoriality.Fam k), SolubleTowers.HasFiniteLevel₅ ρ → IsArtinFamily ρ φ → IsArtinInfiniteComponent ρ φ → IsOne o →
  IsTemperedFamily φ ∧ ∃ (J : Type) (_ : Fintype J) (a b : J → ℕ) (L : J → Fld) (_ : ∀ j, NumberField (L j)) (h : ∀ j, k ≤ L j)
    (η : ∀ j, Cusp (L j) (Fin 1)) (o' : ∀ j, TotallyRealAndCMFunctoriality.Fam (L j)) (x y : J → TotallyRealAndCMFunctoriality.Fam k),
    (∀ j, (η j).Unitary ∧ IsOne (o' j) ∧ (∀ t, RankinSelbergTheory.Du (η j) (Hecke.one (L j)).cusp t → t = 0) ∧
      IndFin (h j) (famC (η j)) (x j) ∧ IndInf (h j) (famC (η j)) (x j) ∧ IndFin (h j) (o' j) (y j) ∧ IndInf (h j) (o' j) (y j)) ∧
    addFamily φ (addFamily (familySum fun p : Σ j, Fin (b j) => x p.1) (familySum fun p : Σ j, Fin (a j) => y p.1)) =
      addFamily (familySum fun _ : Fin N => o) (addFamily (familySum fun p : Σ j, Fin (a j) => x p.1) (familySum fun p : Σ j, Fin (b j) => y p.1))
def ArtinFamilyFunctionalEquation : Prop := AllK fun k _ => ∀ N (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (φ : TotallyRealAndCMFunctoriality.Fam k), SolubleTowers.HasFiniteLevel₅ ρ → IsArtinFamily ρ φ → IsArtinInfiniteComponent ρ φ → HasMeromorphicFunctionalEquation φ ∧ IsTemperedFamily φ
def ArtinLFunctionOfBrauer : Prop := SupercuspidalCorrespondenceExists → BrF → EpsilonInductivityDegreeZero → RankinSelbergPairFunctionalEquation → DuD → InfiniteLFactorGammaRealProduct → InducedFiniteFactors → InducedParameterCompatibility → ArtinFamilyFunctionalEquation
def PermutationRepresentationFamily : Prop := ForallNumberFieldPairs fun f k _ _ h => ∃ (N : ℕ) (ρ : Gal f →* WeilDeligneTheory.Mat N ℂ), SolubleTowers.HasFiniteLevel₅ ρ ∧
  ∀ (o : TotallyRealAndCMFunctoriality.Fam k) (i : TotallyRealAndCMFunctoriality.Fam f), IsOne o → IndFin h o i → IndInf h o i → IsArtinFamily ρ i ∧ IsArtinInfiniteComponent ρ i
def InducedTrivialEpsilonFormula : Prop := ForallNumberFieldPairs fun f k _ _ h => ∀ (o : TotallyRealAndCMFunctoriality.Fam k) (i : TotallyRealAndCMFunctoriality.Fam f) c, IsOne o → IndFin h o i → IndInf h o i →
  eG c i = eG (upC h c) o
def InducedTrivialEpsilonReduction : Prop := SupercuspidalCorrespondenceExists → ArtinFamilyFunctionalEquation → PermutationRepresentationFamily → RankinSelbergPairFunctionalEquation → DuD → InfiniteLFactorGammaRealProduct → InducedFiniteFactors → InducedParameterCompatibility → InducedTrivialEpsilonFormula
def EpsilonInductionReduction : Prop := AutomorphicHypotheses → DuD → EpsilonInductivityDegreeZero → InducedTrivialEpsilonFormula → ConductorComparison → DDc → InducedFamilyParameterComparison → InducedFiniteFactors → InducedParameterCompatibility → ForallLocalLanglands fun ε rec =>
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], EpsInd F ε rec K
def GaloisRepresentationOnModel : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ N (r : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous r →
  ∃ (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (φ₀ : TotallyRealAndCMFunctoriality.Fam k), SolubleTowers.HasFiniteLevel₅ ρ ∧ IsArtinFamily ρ φ₀ ∧ IsArtinInfiniteComponent ρ φ₀ ∧ (∃ φ : Fam K N, φ.Gal r) ∧
    ∀ φ : Fam K N, φ.Gal r → FamPar σ φ φ₀
def GalP : Prop := AutomorphicHypotheses → GaloisFamilyUniqueness → DDc → GaloisRepresentationOnModel
def ArtinLFunctionEveryField : Prop := ∀ (F : Type) [Field F] [NumberField F] N (ρ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (φ : Fam F N)
  (A : Aux F), Continuous ρ → φ.Gal ρ → (∀ g, (ρ' g).val = (ρ g⁻¹).valᵀ) →
  ∀ v (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) s, InverseLocalLFactor₂ A φ (.inl v) s = Φ.euler ρ' ((RamanujanSelberg.q v : ℂ) ^ (-s))
def ArtinEveryFieldReduction : Prop := GaloisRepresentationOnModel → ArtinFamilyFunctionalEquation → ArtinLFunctionEveryField → HermitianFamilyProperties → RootNumberUnitNorm → ConductorComparison → DFc → DIc → DDc → InfiniteLFactorGammaRealProduct →
  ForallLocalLanglands fun ε _ => ∀ (F : Type) [Field F] [NumberField F], ArtinFunctionalEquation F ε
def PoleOrderReduction : Prop := AutomorphicHypotheses → TransferCuspidality.CuspidalityInputs → InfiniteLFactorGammaRealProduct → DuD → IsobaricSumPairProperties → DFc → DIc → DDc → WKc → CDc →
  ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], Orders F ε rec
def DedekindZetaReduction : Prop := AutomorphicHypotheses → DuD → RankinSelbergPairFunctionalEquation → DFc → DIc → CDc → HermitianFamilyProperties → RootNumberUnitNorm → ConductorComparison → DedekindZetaAsAutomorphicL
def DirichletLFunctionReduction : Prop := AutomorphicHypotheses → AdmissibleModelClauses → AutomorphicRepresentation.SatLink → GaloisFamilyUniqueness → (ForallLocalLanglands fun ε _ => ArtinFunctionalEquation ℚ ε) → CompletedLFunctionResults.Dirichlet
def ParameterOperationsReduction : Prop := AutomorphicHypotheses → AdmissibleModelClauses → LocalCorrespondence.LLC → DDc → ParameterOperationsExist
end CompletedLFunctionTheory
