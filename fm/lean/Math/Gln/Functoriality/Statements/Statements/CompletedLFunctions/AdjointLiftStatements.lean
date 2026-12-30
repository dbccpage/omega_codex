import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLift
import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.GL3Pieri
open NumberField IsDedekindDomain Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP Unr sat)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC InC InJ)
open AutomorphicRepComparison (famC FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsRepresentationOfModelCuspForm AdmissibleModelClauses AutomorphicHypotheses)
open WeilDeligneDictionary (ForAllNumberFieldModels)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
open CyclicBaseChange.A (cx IsTwistedSelfDual Tm FSk AsL Quad HasPlaceMean IsSym2F)
open ArtinSatoTate (sa saI)
open AutomorphicTensorProduct (CF und fd tens)
open BaseChangeAndInduction (UH)
def TotallyComplexQuadraticStatement : Prop := Quad fun k k' _ _ _ σ η C => IsTotallyComplex k → ∀ (ρ : CF k') (χ : Hecke k), ρ.f.Unitary → UH χ →
  ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ S' ⊇ S,
    ((∀ t, ¬ CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ (cx χ) t) → AsL C.le ρ (cx χ) S' 1 ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' 1) ∧
    ∀ t : ℝ, CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ (cx χ) t →
      (AsL C.le ρ (cx χ) S' (fun s => s - 1 - t * Complex.I) ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' 1) ∨
      (AsL C.le ρ (cx χ) S' 1 ∧ AsL C.le ρ (fun v => cx χ v * cx η v) S' fun s => s - 1 - t * Complex.I)
def AsX : Prop := AutomorphicTensorProduct.In → TotallyComplexQuadraticStatement
structure TotallyComplexQuadraticExt (F : Fld) [NumberField F] where
  E : Fld
  [nE : NumberField E]
  s : CharactersWithLocalConditions.G
  σ : E ≃+* E
  η : Hecke F
  C : CycExt F E 2 s σ η
  tc : IsTotallyComplex E
instance {F : Fld} [NumberField F] (Q : TotallyComplexQuadraticExt F) : NumberField Q.E := Q.nE
def QEx : Prop := AllK fun F _ => {η | ∃ Q : TotallyComplexQuadraticExt F, Q.η = η}.Infinite ∧ ∀ Q : TotallyComplexQuadraticExt F, SolubleTowers.Adm F → SolubleTowers.Adm Q.E
def AllAd (P : ∀ (k : Fld) [NumberField k], Prop) : Prop := ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → P k
def WeakBaseChangeAdmissible : Prop := ForallNumberFieldPairs fun F K _ _ h => SolubleTowers.Adm F → SolubleTowers.Adm K → ∀ ρ : UC F, ∃ A : Multiset (UC K),
  ∀ᶠ w in cofinite, saI A w = (sa ρ (und h w)).map (· ^ fd h w)
def WeakTensorProductAdmissible : Prop := AllAd fun k _ => ∀ π π' : UC k, Tm {π} → ∃ Z : Multiset (UC k), ∀ᶠ v in cofinite, saI Z v = tens (sa π v) (sa π' v)
def WeakTransfersAdmissible : Prop := AutomorphicHypotheses → AdmissibleModelClauses → WeakBaseChangeAdmissible ∧ WeakTensorProductAdmissible
def BCa : Prop := AllAd fun F _ => ∀ (ρ : UC F) (χ : Hecke F), Tm {ρ} → UH χ →
  ∃ (Q : ℕ → TotallyComplexQuadraticExt F) (ρ' : ∀ i, UC (Q i).E), (∀ i, SolubleTowers.Adm (Q i).E) ∧
    (∀ i j, HasPlaceMean (fun v => cx (Q i).η v * conj (cx (Q j).η v)) (if i = j then 1 else 0)) ∧ ∀ i,
    (∀ᶠ w in cofinite, sa (ρ' i) w = (sa ρ (und (Q i).C.le w)).map (· ^ fd (Q i).C.le w)) ∧
    (IsTwistedSelfDual (ρ' i) (fun w => cx χ (und (Q i).C.le w) ^ fd (Q i).C.le w) ↔ IsTwistedSelfDual ρ (cx χ))
def BCx : Prop := QEx → WeakBaseChangeAdmissible → BCa
def FSa : Prop := AllAd FSk
def FSx : Prop := TotallyComplexQuadraticStatement → BCa → FSa
def RankThreeTensorConstituent : Prop := AllAd fun k _ => ∀ (π Y : UC k) (X : Multiset (UC k)), π.1.1 = 3 → Tm {π} →
  (∀ᶠ v in cofinite, saI X v = tens (sa π v) (sa π v)) → (∀ᶠ v in cofinite, sa Y v = (sa π v).map fun a => (sa π v).prod * a⁻¹) → Y ∈ X
def A1y : Prop := FSa → WeakTensorProductAdmissible → RankThreeTensorConstituent
def AdF : Prop := ∀ (x : LocalCorrespondence.LF) (M : LocalCorrespondence.LocalFieldModel x) n (V : LocalCorrespondence.WD x n), 0 < n → (∃ U : LocalCorrespondence.WD x (n * n - 1), IsAdjointWeilDeligne V U) ∧
  ∀ l (U : LocalCorrespondence.WD x l), IsAdjointWeilDeligne V U → ∀ o : WeilDeligneTheory.Par M.pt, (∀ φ, tenP φ o = φ) → M.par U + o = tenP (M.par V) (dualP (M.par V))
def AdA : Prop := ArchimedeanWeilGroup.ForallComplexEmbeddings fun _ _ τ => ∀ n (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)), 0 < n →
  (∃ R : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin (n * n - 1) → ℂ), IsAdjointRepresentation a R) ∧
  ∀ l (R : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin l → ℂ)) c, IsAdjointRepresentation a R → Cls a c → Cls R fun x => c x * c x⁻¹ - 1
def SqF : Prop := ∀ (x : LocalCorrespondence.LF) (M : LocalCorrespondence.LocalFieldModel x) (V : LocalCorrespondence.WD x 3), (∃ U : LocalCorrespondence.WD x 6, IsSymSquareWeilDeligne V U) ∧
  ∀ (U : LocalCorrespondence.WD x 6) ψ, IsSymSquareWeilDeligne V U → IsSym2F M.pt (M.par V) ψ → M.par U = ψ
def SqA : Prop := ArchimedeanWeilGroup.ForallComplexEmbeddings fun _ _ τ => ∀ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 3 → ℂ),
  (∃ R : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 6 → ℂ), ArchimedeanLanglandsParameter.IsSym 2 a R) ∧
  ∀ (R : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 6 → ℂ)) c, ArchimedeanLanglandsParameter.IsSym 2 a R → Cls a c → Cls R fun x => (c x ^ 2 + c (x * x)) / 2
section
variable {k : Fld} [NumberField k]
def addFamily (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k := ⟨fun v => φ.fin v + ψ.fin v, fun w => φ.re w + ψ.re w, fun w => φ.co w + ψ.co w⟩
def IsOne (o : TotallyRealAndCMFunctoriality.Fam k) : Prop := ∀ φ, tenF φ o = φ
def SqI (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : Prop := (∀ v, IsSym2F (ptV k v) (φ.fin v) (ψ.fin v)) ∧
  (∀ w x, InC x ∨ InJ x → trR (ψ.re w) x = (trR (φ.re w) x ^ 2 + trR (φ.re w) (x * x)) / 2) ∧
  ∀ w x, InC x → trC (ψ.co w) x = (trC (φ.co w) x ^ 2 + trC (φ.co w) (x * x)) / 2
end
def AdjointLiftOnModels : Prop := ForAllNumberFieldModels fun k _ K _ _ σ =>
  (∀ n (φ : Fam K n) φ₀ ψ₀ o, 0 < n → FamPar σ φ φ₀ → IsOne o → tenF φ₀ (dualF φ₀) = addFamily ψ₀ o →
    (∃ ψ : Fam K (n * n - 1), IsAdjointFamily φ ψ) ∧ ∀ ψ : Fam K (n * n - 1), IsAdjointFamily φ ψ → FamPar σ ψ ψ₀) ∧
  ∀ (φ : Fam K 3) φ₀ ψ₀, FamPar σ φ φ₀ → SqI φ₀ ψ₀ → (∃ ψ : Fam K 6, IsSymmetricSquare φ ψ) ∧ ∀ ψ : Fam K 6, IsSymmetricSquare φ ψ → FamPar σ ψ ψ₀
def AdjointLiftOnModelsReduction : Prop := AdF → AdA → SqF → SqA → AdjointLiftOnModels
def AdjointLiftOfTempered : Prop := AllAd fun k _ => ∀ n (π : Cusp k (Fin n)), 0 < n → π.Unitary → AutomorphicRepComparison.IsTemperedFamily (famC π) → ∃ ψ₀ o, IsOne o ∧
  tenF (famC π) (dualF (famC π)) = addFamily ψ₀ o ∧ IsSumOfCuspidalParameters ψ₀ (n * n - 1) {0} ∧ (∀ t, IsTemperedAtEmbedding ψ₀ t) ∧ (2 ≤ n → HasFunctionalEquationWithPoles ψ₀ 0) ∧
  ∀ (K : Type) [Field K] [NumberField K] (σ : k ≃+* K) a, IsSatakeFrobeniusEigenvalueFamily σ (famC π) a → IsSatakeFrobeniusEigenvalueFamily σ ψ₀ (TransferCuspidality.ad a)
def AdX : Prop := AutomorphicHypotheses → AdmissibleModelClauses → DuD → RankinSelbergPairFunctionalEquation → IsobaricSumPairProperties → InducedParameterCompatibility → AdjointLiftOfTempered
def SymmetricSquareGLThree : Prop := AllAd fun k _ => ∀ π : Cusp k (Fin 3), π.Unitary → ∃ ψ₀, IsSumOfCuspidalParameters ψ₀ 6 {0} ∧ SqI (famC π) ψ₀ ∧ (∀ t, IsTemperedAtEmbedding ψ₀ t) ∧
  ∀ (K : Type) [Field K] [NumberField K] (σ : k ≃+* K) a, IsSatakeFrobeniusEigenvalueFamily σ (famC π) a → IsSatakeFrobeniusEigenvalueFamily σ ψ₀ fun v => CyclicBaseChange.sym2 (a v)
def SqX : Prop := AutomorphicHypotheses → AdmissibleModelClauses → InducedParameterCompatibility → RankThreeTensorConstituent → SymmetricSquareGLThree
def AdjointSymmetricLiftsReduction : Prop := AutomorphicHypotheses → AdmissibleModelClauses → TransferCuspidality.CuspidalityInputs → DIc → WKc → TwistedSumProperties → AdjointLiftOnModels → AdjointLiftOfTempered → SymmetricSquareGLThree → ForallLocalLanglands fun ε rec =>
  Lifts ε rec (AutomorphicRepresentation.Formal rec) ∧ ∀ M, AutomorphicRepresentation.Isobaric rec M → Lifts ε rec (AutomorphicRepresentation.Automorphic rec M)
def SatoTateRankTwoReduction : Prop := TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdmissibleTransfers → TransferCuspidality.SymCrit → AutomorphicRepresentation.FamLink → TransferCuspidality.Adm fun F _ _ => SatoTate F ∧ TrichotomySatoTateRankTwo F
def SymmetricSquareLiftFormsGLThree : Prop := TransferCuspidality.Adm fun F _ _ => ∀ f : RamanujanSelberg.Form F, f.n = 3 → CyclicBaseChange.Unr f → CyclicBaseChange.Lift f 2 0
def S2L : Prop := AutomorphicHypotheses → TransferCuspidality.CuspidalityInputs → LocalCorrespondence.LLC → SymmetricSquareGLThree → SymmetricSquareLiftFormsGLThree
def RankThreeFormsReduction : Prop := TransferCuspidality.AdmissibleTransfers → SymmetricSquareLiftFormsGLThree → TransferCuspidality.Adm DichotomySatoTateRankThree
end CompletedLFunctionTheory
