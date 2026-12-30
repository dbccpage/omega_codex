import Gln.Functoriality.AdmissibleClasses.IteratedClass.Towers
import Gln.Functoriality.AdmissibleClasses.MainClauses.Statement
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.P.W
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N (wS IndS CharacterSystemRestriction cS IsCharacterSystem Lvl Deep IsDisjointOver PrimeIndexedFunctionSystem AIx BCx)
open AdmissibleClasses.Q (CyclicAlternatingTower Tr IsRestrictedIterationField)
structure FieldClassClosure (𝒞 : Fld → Prop) : Prop where
  cm : ∀ (k : Fld) [NumberField k], IsCMField k → 𝒞 k
  anc : ∀ (K : Fld) [NumberField K], 𝒞 K → ∃ (F L : Fld) (_ : NumberField F) (_ : NumberField L), IsTotallyReal F ∧ F ≤ K ∧ K ≤ L ∧
    GalOver F L ∧ ∀ (k : Fld) [NumberField k], IsCMField k → F ≤ k → 𝒞 (L ⊔ k)
  rad : ∀ (K M : Fld) [NumberField K] [NumberField M], K ≤ M → 𝒞 K → 𝒞 M → ∃ (N : Fld) (_ : NumberField N), GalOver K N ∧ M ≤ N ∧
    ∀ E : Fld, K ≤ E → SolStep E N → 𝒞 E
structure Fr (𝒞 : Fld → Prop) : Prop extends FieldClassClosure 𝒞 where
  tp : ∀ (K : Fld) [NumberField K], 𝒞 K → ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), SolubleTowers.HasTensorProducts h
  t4 : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ π : UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
  span : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam K P hP)
  mix : ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → 𝒞 K → 𝒞 K' → Tr K K'
def ExactLiftPropertiesOfFrame : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → ∀ 𝒞, Fr 𝒞 → MainClauseHypotheses 𝒞
def IsGaloisCyclicAlternatingTower (k M : Fld) : Prop := GalOver k M ∧ CyclicAlternatingTower k M
def IsAlternatingAdmissibleSoluble (K : Fld) : Prop := ∃ (F M : Fld) (_ : NumberField F) (_ : NumberField M), IsTotallyReal F ∧ IsGaloisCyclicAlternatingTower F M ∧ F ≤ K ∧ SolStep K M
def IsAlternatingAdmissible (K : Fld) : Prop := ∃ (F M : Fld) (_ : NumberField F) (_ : NumberField M), IsTotallyReal F ∧ IsGaloisCyclicAlternatingTower F M ∧ F ≤ K ∧ K ≤ M
def TwT : Prop := ∀ (k K X : Fld) [NumberField k] [NumberField X], CyclicAlternatingTower k K → CyclicAlternatingTower (k ⊔ X) (K ⊔ X)
def ThmN : Prop := ∀ (k K M : Fld) [NumberField k] [NumberField K] [NumberField M], IsRestrictedIterationField k → IsGaloisCyclicAlternatingTower k M → k ≤ K → SolStep K M →
  IsRestrictedIterationField K ∧ Tr k K
def DisjointExtensionAdjunction : Prop := ∀ (F F' M M' K K' : Fld) [NumberField F] [NumberField F'] [NumberField M] [NumberField M'] [NumberField K]
  [NumberField K'], F ≤ F' → GalOver F M → IsDisjointOver F F' M → F ≤ K → K ≤ M → K' = K ⊔ F' → M' = M ⊔ F' →
  Tr F F' → Tr F K → Tr K M → Tr F' K' → Tr K' M' → Tr K K'
def Mix (𝒞 : Fld → Prop) : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → 𝒞 K → 𝒞 K' → Tr K K'
def ExactTransfersImplication : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → TwT → Q.AdmissibleFieldsInClass → Q.TowerExactLifts → ThmN → DisjointExtensionAdjunction → Mix IsAlternatingAdmissibleSoluble
def FieldClassClosureConjunction : Prop := TwT ∧ FieldClassClosure SolubleTowers.Adm ∧ FieldClassClosure IsAlternatingAdmissibleSoluble ∧ FieldClassClosure IsAlternatingAdmissible
def TFr : Prop := FieldClassClosure IsAlternatingAdmissibleSoluble → Q.AdmissibleFieldsInClass → Q.LocalSpanOnClass → ThmN → Mix IsAlternatingAdmissibleSoluble → Fr IsAlternatingAdmissibleSoluble
theorem exactLiftProperties_admissible_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (tk : ExactLiftPropertiesOfFrame) (tm : ExactTransfersImplication) (tf : FieldClassClosureConjunction) (tr : TFr) (ap : Q.AdmissibleFieldsInClass) (sp : Q.LocalSpanOnClass) (tx : Q.TowerExactLifts)
    (n : ThmN) (g : DisjointExtensionAdjunction) : MainClauseHypotheses IsAlternatingAdmissibleSoluble :=
  tk hG _ (tr tf.2.2.1 ap sp n (tm hG tf.1 ap tx n g))
end AdmissibleClasses.P.W
