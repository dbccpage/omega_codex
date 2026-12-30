import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.RankOneConverse
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.Q
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts TPw IsTensorAt PrimeCyclicTowerLe HasFiniteLevel₅ MatchesAlmostEverywhere₂ Sol)
open SolubleTowers.N (wS IsExactInduction IsExactBaseChange₂ IsExactTensor AIx BCx TPx)
def SolubleTensorProduct (F k : Fld) [NumberField F] : Prop := F ≤ k ∧
  ∀ (X K : Fld) [NumberField K] (h : F ≤ K), SolStep Q0 X → K = k ⊔ X → HasTensorProducts h
def IsIterationField (k : Fld) : Prop := ∃ (F : Fld) (_ : NumberField F), SolubleTensorProduct F k
def T4 (k : Fld) : Prop := ∀ [NumberField k] (π : AutomorphicRepresentationsGL.UC k), CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
def IsRestrictedIterationField (k : Fld) : Prop := IsIterationField k ∧ T4 k
def GqC (k : Fld) : Prop := IsIterationField k ∧ CyclicBaseChange.C.TCx k
def Prim (k K : Fld) (N : ℕ) : Prop := k ≤ K ∧ 0 < N ∧ ∃ (A : Type) (_ : Group A) (ξ : Gal k →* A),
  (∀ g, ξ g = 1 ↔ (g : G) ∈ Gal K) ∧ ∀ g, ξ g ^ N = 1 ∧ (ξ g = 1 ∨ (orderOf (ξ g)).Prime)
section
variable {k K : Fld} [NumberField k] [NumberField K]
def AIw (h : k ≤ K) : Prop := ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A
def BCu (h : k ≤ K) : Prop := ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ ∀ w, UnrIn h (und h w) → SphI A (und h w) →
  SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def IsPrimitiveLiftingStep (h : k ≤ K) (N : ℕ) : Prop := Prim k K N ∧ AIw h ∧ BCu h
end
def SolubleTranslatesAreSteps (k K : Fld) (N : ℕ) : Prop := k ≤ K ∧ ∀ (X k' K' : Fld) [NumberField k'] [NumberField K'] (h : k' ≤ K'),
  SolStep Q0 X → k' = k ⊔ X → K' = K ⊔ X → IsPrimitiveLiftingStep h N
def ACa : Prop := CyclicBaseChange.C.ArthurClozel₂ fun _ => True
def InfAForAllFields : Prop := CyclicBaseChange.C.InfCharCompatibility fun _ => True
def StrongMultiplicityOneCoprime : Prop := ∀ (K : Fld) [NumberField K] (N : ℕ), 0 < N → ∀ A B : Isob K,
  (∀ᶠ w in cofinite, (fQ w).Coprime N → satI A w = satI B w) → A = B
def TowerBaseChange : Prop := ∀ (n : ℕ) (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), PrimeCyclicTowerLe n k K → ∀ A : Isob k,
  ∃ A', rank A' = rank A ∧ (AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' ∧ A.card ≤ A'.card ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def SolubleRationalExtensionFacts : Prop := SolStep Q0 Q0 ∧ (∀ X Y : Fld, SolStep Q0 X → SolStep Q0 Y → SolStep Q0 (X ⊔ Y)) ∧
  (∀ (k X : Fld) [NumberField k], SolStep Q0 X → ∃ (_ : NumberField (k ⊔ X : Fld)) (n : ℕ), PrimeCyclicTowerLe n k (k ⊔ X)) ∧
  ∀ (F L X : Fld) [NumberField F], SolStep F L → SolStep Q0 X → SolStep F (L ⊔ X)
def CyclicSolubleTranslatesAreSteps : Prop := Cyc fun k K _ _ d _ _ _ C => SolubleTranslatesAreSteps k K d
def Step1G : Prop := ∀ (F k K : Fld) [NumberField F] [NumberField k] [NumberField K] (h : F ≤ k) (a : k ≤ K) (N : ℕ), IsPrimitiveLiftingStep a N → HasTensorProducts h →
  ∀ X Z : Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, IsTensorAt (h.trans a) (fun w => SplitIn a (und a w)) X Z B ∧
    ∀ w, SolubleTowers.Gd (h.trans a) (X + Z) w → SphI B w
def AuxiliarySolubleField : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (N : ℕ), Prim k K N → ∀ w : AutomorphicTensorProduct.Pl K,
  UnrIn h (und h w) → ¬ SplitIn h (und h w) →
  ∃ (X M K' : Fld) (_ : NumberField M) (_ : NumberField K') (a : K ≤ K') (b : M ≤ K'),
    M = k ⊔ X ∧ K' = K ⊔ X ∧ SolStep Q0 X ∧ (∀ P hP, (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w → Ine P ≤ Gal X) ∧
    (∃ x, und a x = w ∧ fd a x = 1 ∧ SplitIn b (und b x)) ∧
    ∀ᶠ x in cofinite, (fQ x).Coprime N → SplitIn h (und h (und a x)) ∧ fd a x = 1 ∧ SplitIn b (und b x)
def TensorProductAscent : Prop := ∀ (F k K : Fld) [NumberField F] [NumberField k] [NumberField K] (N : ℕ), SolubleTensorProduct F k → SolubleTranslatesAreSteps k K N → SolubleTensorProduct F K
def ExactBaseChangeSpherical : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → IsExactBaseChange₂ K A A' →
  ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w)
def ClassPropertyAscends : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → T4 k → AIx k K → T4 K
def AdmissibleFieldsInClass : Prop := ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → IsRestrictedIterationField k
def Up (𝒞 : Fld → Prop) : Prop := ∀ (k K : Fld) [NumberField k] (n : ℕ), 𝒞 k → PrimeCyclicTowerLe n k K → 𝒞 K
def WeakTensorProductOnClass : Prop := ∀ (k : Fld) [NumberField k], IsIterationField k → TPw k
def SolubleArtinOnClass : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ), IsIterationField F → HasFiniteLevel₅ ρ → Sol ρ → ∃ A : Isob F, MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)
def LocalSpanOnClass : Prop := ∀ (k : Fld) [NumberField k], IsIterationField k → ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP)
def RealizationComparisonOnClass : Prop := ∀ (k : Fld) [NumberField k], IsIterationField k → ∀ (A : Isob k) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k)),
  LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
def T3G : Prop := ∀ (k : Fld) [NumberField k], IsIterationField k → ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → wS B = wS X * wS Z
def ExactTensorProductOnClass : Prop := ∀ (k : Fld) [NumberField k], IsIterationField k → TPx k
def ExactCyclicLiftOnClass : Prop := Cyc fun k k' _ _ _ _ _ _ C => IsIterationField k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → IsExactBaseChange₂ k' A A') ∧ (IsWeakAutomorphicInduction C.le A' A → IsExactInduction k A' A)
def DelG : Prop := ∀ (k : Fld) [NumberField k], IsIterationField k → ∀ π : CF k, π.f.Unitary →
  (∃ v, ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (localComponentClass π.f v), Ex c 0) → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}
def LowRankTemperedOnClass : Prop := ∀ (k : Fld) [NumberField k], IsIterationField k → ∀ π : CF k, π.f.Unitary → π.rk ≤ 3 → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}
def TowerBaseChangeReduction : Prop := ACa → InfAForAllFields → TowerBaseChange
def CyclicStepReduction : Prop := ACa → CyclicSolubleTranslatesAreSteps
def TStep1G : Prop := StrongMultiplicityOneCoprime → Step1G
def TensorProductAscentReduction : Prop := StrongMultiplicityOneCoprime → TowerBaseChange → SolubleRationalExtensionFacts → Step1G → AuxiliarySolubleField → TensorProductAscent
def AdmissibleInClassReduction : Prop := SolubleRationalExtensionFacts → AdmissibleFieldsInClass
def FieldClassAscentReduction : Prop := CyclicSolubleTranslatesAreSteps → TensorProductAscent → Up IsIterationField
def WeakTensorProductReduction : Prop := SolubleRationalExtensionFacts → WeakTensorProductOnClass
def SolubleArtinReduction : Prop := ACa → TowerBaseChange → SolubleRationalExtensionFacts → Up IsIterationField → WeakTensorProductOnClass → SolubleArtinOnClass
def ExactLiftsOfWeakTensor : Prop := ACa → Up IsIterationField → WeakTensorProductOnClass → SolubleArtinOnClass → LocalSpanOnClass ∧ RealizationComparisonOnClass ∧ T3G ∧ ExactTensorProductOnClass ∧ ExactCyclicLiftOnClass
def TDelG : Prop := SolubleRationalExtensionFacts → T3G → DelG
def LowRankTemperedReduction : Prop := SolubleRationalExtensionFacts → LowRankTemperedOnClass
def IterationClassAscentReduction : Prop := ACa → Up IsIterationField → ExactCyclicLiftOnClass → ClassPropertyAscends → Up IsRestrictedIterationField
end AdmissibleClasses.Q
