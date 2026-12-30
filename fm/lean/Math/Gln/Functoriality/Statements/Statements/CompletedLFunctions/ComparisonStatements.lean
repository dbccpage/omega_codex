import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Consistency
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV psi locR epsPsi)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC)
open AdmissibleField.In (atEm tenC IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsSymmetricPowerFamily IsRepresentationOfModelCuspForm ExtendsToCompletion AutomorphicHypotheses AdmissibleModelClauses)
open WeilDeligneDictionary (ForAllNumberFieldModels ForAllExtensionModels FinPar ptOf)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
def cOf {k : Fld} {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (A : Aux K) : kˣ := Units.map σ.symm.toMonoidHom A.c
def ForallLocalLanglands (P : LocalCorrespondence.EpsilonFactorFunction → LocalCorrespondence.Rec → Prop) : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → P ε rec
def ForallNumberFieldPairs (P : ∀ (f k : Fld) [NumberField f] [NumberField k], f ≤ k → Prop) : Prop :=
  ∀ (f k : Fld) [NumberField f] [NumberField k] (h : f ≤ k), P f k h
def DAc : Prop := ArchimedeanWeilGroup.ForallComplexEmbeddings fun F _ τ => ∀ n (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)),
  (ArchimedeanWeilGroup.IsRealEmbedding τ → ∀ φ, Cls a (trR φ) → (∀ s, ArchLocalLFactorInv a True s = LR φ s) ∧ (∀ c s, archimedeanEpsilon a True c s = eR c.re φ s) ∧
    ∀ l u, wt a l u ≠ ⊥ ↔ (l, u) ∈ restrictRealParameterToComplex φ) ∧
  (¬ ArchimedeanWeilGroup.IsRealEmbedding τ → ∀ φ, Cls a (trC φ) → (∀ s, ArchLocalLFactorInv a False s = LC φ s) ∧ (∀ c s, archimedeanEpsilon a False c s = eC c φ s) ∧
    ∀ l u, wt a l u ≠ ⊥ ↔ (l, u) ∈ φ)
def CoordW : Prop := ∀ (F : Type) [Field F] (τ : F →+* ℂ) n (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) b l u,
  ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u → ∀ l' u', wt a l' u' ≠ ⊥ ↔ ∃ i, l i = l' ∧ u i = u'
def ArchimedeanParameterReduction : Prop := Coord → CoordW → DAc
def DIc : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (χ : Fam K n) χ₀, FamPar σ χ χ₀ → (Small χ ↔ HasBoundedInfiniteExponents χ₀ (1 / 2)) ∧
  (0 < n → ∃ t, atEm χ₀ t ≠ 0) ∧ (∀ τ, AutomorphicRepresentation.HasExponentRealPart (χ.inf τ) 0 ↔ IsTemperedAtEmbedding χ₀ (τ.comp σ.toRingHom)) ∧ ∀ (A : Aux K) s,
    (∀ w, InverseLocalLFactor₂ A χ (.inr w) s = InfinitePlaceLFactor χ₀ (w.comap σ.toRingHom) s) ∧ InfiniteLFactorInv A χ s = LI χ₀ s ∧
    ∀ ε, ∏ w, epsAt ε A χ (.inr w) s = eI (cOf σ A) χ₀ s
def InfiniteComparisonReduction : Prop := DAc → DIc
def AdditiveCharacterUniqueness : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ (A : Aux K) v c, ExtendsToCompletion σ v c → ∀ y, A.ψ v (c y) = scaledAddChar (cOf σ A) (plE σ v) y
def PsiE : Prop := ∀ (K : Type) [Field K] [NumberField K] (c : Kˣ), ∃ A : Aux K, A.c = c
def DFc : Prop := ForallLocalLanglands fun ε _ => ForAllNumberFieldModels fun k _ K _ _ σ => ∀ (A : Aux K) n (χ : Fam K n) χ₀, FamPar σ χ χ₀ → ∀ v s,
  InverseLocalLFactor₂ A χ (.inl v) s = LF χ₀ (plE σ v) s ∧ epsAt ε A χ (.inl v) s = eF (cOf σ A) χ₀ (plE σ v) s
def FiniteComparisonReduction : Prop := SupercuspidalCorrespondenceExists → AdditiveCharacterUniqueness → DFc
def DDc : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (φ : Fam K n) φ₀, FamPar σ φ φ₀ →
  (∀ φ', IsDualParameterFamily φ φ' → FamPar σ φ' (dualF φ₀)) ∧ (∀ ψ, φ.Iso ψ ↔ FamPar σ ψ φ₀) ∧ (∀ φ₁, FamPar σ φ φ₁ → φ₀ = φ₁) ∧
  ∀ n' (φ' : Fam K n') φ₀' χ, FamPar σ φ' φ₀' → φ.IsTensorFamily φ' χ → FamPar σ χ (tenF φ₀ φ₀')
def DD : Prop := AutomorphicHypotheses → DDc
def WKc : Prop := ForallLocalLanglands fun ε _ => ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (χ : Fam K n) χ₀ T, 0 < n → FamPar σ χ χ₀ → HasFunctionalEquationWithPoles χ₀ T → HasBoundedInfiniteExponents χ₀ 1 →
  Good ε χ T ∧ ∀ A, globalEpsilon ε A χ = eG (cOf σ A) χ₀
def CompletedLFunctionReduction : Prop := Decay → Glue → InfiniteLFactorGammaRealProduct → DFc → DIc → DDc → WKc
def CDc : Prop := AutomorphicRepComparison.AllL fun rec k _ K _ _ σ => ∀ n n' (ρ : Rep K n) (ρ' : Rep K n') π π', IsRepresentationOfModelCuspForm rec σ ρ π → IsRepresentationOfModelCuspForm rec σ ρ' π' →
  π.Unitary → π'.Unitary → ∀ t, (Contra ρ ρ' t ↔ RankinSelbergTheory.Du π π' t) ∧ (ρ'.HasSatakeFamily (fun _ => {1}) → (IsAbs ρ t ↔ RankinSelbergTheory.Du π π' t))
def ContragredientReduction : Prop := AutomorphicHypotheses → CDc
def H1a : Prop := AutomorphicHypotheses → ArchimedeanLanglandsParameter.NormRep → InfiniteLFactorGammaRealProduct → DuD → RankinSelbergPairFunctionalEquation → IsobaricSumPairProperties → DIc → DDc → WKc → CDc →
  ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], Pair F ε rec ∧ IsobaricSumLFunctions F ε rec
def InducedFiniteFactors : Prop := ForallNumberFieldPairs fun f k _ _ h => ∀ (φ : TotallyRealAndCMFunctoriality.Fam k) v,
  (∀ s, ParameterLFactorInv (indFin h φ.fin v) s = ∏ w ∈ (finite_placeLiesOver h v).toFinset, LF φ w s) ∧
  dualP (indFin h φ.fin v) = indFin h (dualF φ).fin v ∧
  ∀ ψ ψ', ResFin h ψ ψ' → tenP (indFin h φ.fin v) (ψ.fin v) = indFin h (tenF φ ψ').fin v
def InducedParameterCompatibility : Prop := (ForallNumberFieldPairs fun f k _ _ h => (∀ φ' φ, IndInf h φ' φ → IndInf h (dualF φ') (dualF φ) ∧
    (∀ ψ ψ', ResInf h ψ ψ' → IndInf h (tenF φ' ψ') (tenF φ ψ)) ∧
    (∀ v s, InfinitePlaceLFactor φ v s = ∏ w with w.comap (incl h) = v, InfinitePlaceLFactor φ' w s) ∧ ((∀ t, IsTemperedAtEmbedding φ' t) → ∀ t, IsTemperedAtEmbedding φ t)) ∧
    ∀ ψ ψ', ResInf h ψ ψ' → (∀ t, IsTemperedAtEmbedding ψ t) → ∀ t, IsTemperedAtEmbedding ψ' t) ∧
  AllK fun k _ => ∀ φ ψ : TotallyRealAndCMFunctoriality.Fam k, (∀ t, IsTemperedAtEmbedding φ t) → (∀ j, IsSymmetricPowerFamily j φ ψ → ∀ t, IsTemperedAtEmbedding ψ t) ∧
    ((∀ t, IsTemperedAtEmbedding ψ t) → ∀ t, IsTemperedAtEmbedding (tenF φ ψ) t) ∧ ∀ χ : TotallyRealAndCMFunctoriality.Fam k, AutomorphicRepComparison.IsTemperedFamily χ → ∀ t, IsTemperedAtEmbedding χ t
def InducedFamilyParameterComparison : Prop := ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ =>
  (∀ n (φ : Fam K n) φ₀ (ψ : Fam F (n * Module.finrank F K)), FamPar σ φ φ₀ → φ.Ind ψ →
    ∃ ψ₀, FamPar s ψ ψ₀ ∧ IndFin h φ₀ ψ₀ ∧ IndInf h φ₀ ψ₀) ∧
  ∀ n (φ : Fam F n) φ₀ (ψ : Fam K n), FamPar s φ φ₀ → φ.Res ψ → ∃ ψ₀, FamPar σ ψ ψ₀ ∧ ResFin h φ₀ ψ₀ ∧ ResInf h φ₀ ψ₀
def Conv : Prop := AutomorphicHypotheses → DDc → InducedFamilyParameterComparison
def BelowC : Prop := ForallLocalLanglands fun _ _ => ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => ∀ n l (χ : Fam F l) (χ' : Fam K n) χ₀ χ₀',
  FamPar s χ χ₀ → FamPar σ χ' χ₀' → IndFin h χ₀' χ₀ → IndInf h χ₀' χ₀ → Below F K χ χ'
def BelowT : Prop := DFc → DIc → InducedFiniteFactors → InducedParameterCompatibility → BelowC
def InducedGlobalEpsilonAgreement : Prop := ForallNumberFieldPairs fun f k _ _ h => ∀ (χ : TotallyRealAndCMFunctoriality.Fam f) (χ' : TotallyRealAndCMFunctoriality.Fam k) T T', HasFunctionalEquationWithPoles χ T → HasFunctionalEquationWithPoles χ' T' → IndFin h χ' χ →
  IndInf h χ' χ → ∀ c c', eG c χ = eG c' χ'
def InducedGlobalEpsilonReduction : Prop := InfiniteLFactorGammaRealProduct → InducedFiniteFactors → InducedParameterCompatibility → InducedGlobalEpsilonAgreement
def LFunctionFormalismReduction : Prop := AutomorphicHypotheses → InfiniteLFactorGammaRealProduct → DuD → IsobaricSumPairProperties → DDc → WKc → InducedFiniteFactors → InducedParameterCompatibility → InducedFamilyParameterComparison → BelowC → InducedGlobalEpsilonAgreement → ForallLocalLanglands fun ε rec =>
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Formalism F ε rec K False ∧
    (AdmissibleModelClauses → SolubleTowers.Admissible F → SolubleTowers.Admissible K → Formalism F ε rec K True)
def TwistedSumProperties : Prop := ForallLocalLanglands fun ε rec => ForAllNumberFieldModels fun k _ K _ _ σ => SolubleTowers.Adm k → ∀ n (ψ : Fam K n) ψ₀ b (P : Prop), 0 < n → FamPar σ ψ ψ₀ →
  IsSumOfCuspidalParameters ψ₀ n {0} → IsSatakeFrobeniusEigenvalueFamily σ ψ₀ b → (P → ∀ t, IsTemperedAtEmbedding ψ₀ t) → Twists ε rec ψ b P
def ComparisonImplication : Prop := AutomorphicHypotheses → AdmissibleModelClauses → TransferCuspidality.CuspidalityInputs → InfiniteLFactorGammaRealProduct → DuD → IsobaricSumPairProperties → DIc → DDc → WKc → CDc → InducedParameterCompatibility → TwistedSumProperties
def H2a : Prop := AutomorphicHypotheses → AdmissibleModelClauses → TransferCuspidality.CuspidalityInputs → TransferCuspidality.SymCrit → TransferCuspidality.SymChr → DDc → InducedParameterCompatibility → TwistedSumProperties → ForallLocalLanglands fun ε rec =>
  ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → SymmetricPowerLFunctions F ε rec ∧ TripleProductLFunctions F ε rec ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → BaseChangeLFunctions F ε rec K ∧ InductionLFunctions F ε rec K
def GaloisFamilyUniqueness : Prop := ∀ (F : Type) [Field F] [NumberField F] N (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (φ φ' : Fam F N),
  φ.Gal ρ → φ'.Gal ρ → φ.Iso φ'
def GalAbs : Prop := AutomorphicRepresentation.SatLink → AutomorphicRepComparison.AllR fun rec => ∀ (F : Type) [Field F] [NumberField F] N (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ)
  (π : Rep F N) (φ : Fam F N) t, Continuous ρ → π.Rec rec φ → φ.Gal ρ → IsAbs π t → ρ = 1
def ArtinAdmissibleReduction : Prop := AutomorphicHypotheses → AdmissibleModelClauses → AutomorphicRepresentation.SatLink → GaloisFamilyUniqueness → GalAbs → (ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], IsobaricSumLFunctions F ε rec) →
  ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → ArtinConjectureAdmissibleKernel F ε
def NonVacuityReduction : Prop := PsiE → CompletedLDataExist
end CompletedLFunctionTheory
