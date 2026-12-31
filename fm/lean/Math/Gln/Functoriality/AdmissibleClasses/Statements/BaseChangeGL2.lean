import Gln.Functoriality.Icosahedral.PatchingDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.DegreeInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.StableClassOfFields
import Gln.Functoriality.AdmissibleClasses.IteratedClass.Defs
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable (𝒞 : Fld → Prop)
def ForTotallyComplexInClass (P : ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], 𝒞 k → P k
def SpectralSidesAgree₃ : Prop := (ForTotallyComplexInClass 𝒞) fun k _ _ => ∀ (D : Dat k) (n : ℕ) (T : Top k n) (μ : Measure (G k n)) E, 2 ≤ n → D.Sig ⊆ T.S' →
  T.v₂ ∉ D.Sig → T.v₃ ∉ D.Sig → (∀ v ∈ D.Sig, Mono D.C (T.F v) ∧ Mono D.C.dual (Fdv (T.F v))) →
  (∃ u ∈ T.S', u ∉ D.Sig ∧ u ≠ T.v₂ ∧ u ≠ T.v₃ ∧ Mono D.C (T.F u) ∧ Mono D.C.dual (Fdv (T.F u))) → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ E →
  SumTOriginalVariables D.C μ E T.f = SumTOriginalVariables D.C.dual μ E (DualTestFunction T.f)
def BaseChangeToSplitExtension : Prop := (ForTotallyComplexInClass 𝒞) fun k _ _ => ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L), (∀ v ∈ D.Sig, SplitIn h v) →
  ∃ A : Isob L, AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧ (∀ w, und h w ∉ D.Sig → SphI A w ∧ satI A w = (satI {D.π} (und h w)).map (· ^ fd h w)) ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {D.π} (φ.comp (incl h))
def TraceComparisonConclusion : Prop := GeometricSide → (SpectralSidesAgree₃ 𝒞) → (ForTotallyComplexInClass 𝒞) fun k _ _ => ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)),
  2 ≤ k.relfinrank L → D.Sig ⊆ S → (∃ u ∈ S, u ∉ D.Sig) → (∀ v ∈ S, SplitIn h v) →
  (∀ j < k.relfinrank L, VoronoiFormula D.C S j ∧ VoronoiFormula D.C.dual S j) → TopLevelIdentityConsequence h D.C S
end CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass
namespace CyclicBaseChange.E.S.TotallyComplexImplications.GoodPairsOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure zI IsUnipotentEquivariant₂)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
open BaseChangeAndInduction (MeromorphicEq rankinSelbergGammaFactor gC)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass (ForTotallyComplexInClass)
variable (𝒞 : Fld → Prop)
def UnitaryCuspTemperedness : Prop := (ForTotallyComplexInClass 𝒞) fun k _ _ => (∀ D : Dat k, ∃ z, HasCharacterExponents D z) ∧ ∀ (n : ℕ) (hn : 0 < n) (π : Cusp k (Fin n)) v, π.Unitary → Cen π.1 0 →
  AutomorphicRepresentationsGL.SCusp (π.loc v) → Tm π hn
def TripleProductLFunction₃ : Prop := (ForTotallyComplexInClass 𝒞) fun k _ _ => ∀ (D : Dat k) z u (n : ℕ) (hn : 0 < n) (σ τ : Cusp k (Fin n)) P Pd ε e₁ u₁ l y e₂ u₂ l' y', HasCharacterExponents D z →
  u ∉ D.Sig → Tm σ hn → Tm τ hn → Ok D z u σ τ → IsLocalFactorData σ τ P Pd ε → RankinSelbergTheory.Ind σ e₁ u₁ l y → RankinSelbergTheory.Ind τ e₂ u₂ l' y' →
  (∀ v a, (y v a).re = 0 ∧ (y' v a).re = 0) → ∃ (f g : ℂ → ℂ) (x : ℝ), Hol f ∧ Hol g ∧
    (∀ s : ℂ, x < s.re → ∃ a₁ a₂ b₁ b₂, HasShiftedEulerProduct P (z 0) s a₁ ∧ HasShiftedEulerProduct P (z 1) s a₂ ∧ HasShiftedEulerProduct Pd (-z 0) s b₁ ∧ HasShiftedEulerProduct Pd (-z 1) s b₂ ∧
      f s = a₁ * a₂ ∧ g s = b₁ * b₂) ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 →
    f s = gI l l' y y' (D.l 0) (D.t 0) s * gI l l' y y' (D.l 1) (D.t 1) s * ((∏ᶠ v, ε v (s + z 0 v)) * ∏ᶠ v, ε v (s + z 1 v)) * g (1 - s)
def GoodPairsProperty : Prop := (ForTotallyComplexInClass 𝒞) fun k _ _ => ∀ (D : Dat k) z u (n : ℕ) (hn : 0 < n) (σ τ : Cusp k (Fin n)) (μ : Measure (G k n)) E κ
  (P₁ P₂ : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) Φ₁ Φ₂, HasCharacterExponents D z → u ∉ D.Sig → Tm σ hn → Tm τ hn → Ok D z u σ τ → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ E → Kap κ →
  AdmΦ Φ₁ → AdmΦ Φ₂ → ∀ φ₁ φ₁' φ₂ φ₂', IsPureWithGoodArchFactor true σ φ₁ → IsPureWithGoodArchFactor false τ φ₁' → IsPureWithGoodArchFactor true σ φ₂ → IsPureWithGoodArchFactor false τ φ₂' →
  FourVectorIdentity D.C μ E κ φ₁ φ₁' φ₂ φ₂' (RankinSelbergTheory.pureTensor₃ P₁ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₁)) (RankinSelbergTheory.pureTensor₃ P₂ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₂))
end CyclicBaseChange.E.S.TotallyComplexImplications.GoodPairsOverClass
namespace CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
variable (𝒞 : Fld → Prop)
def ForExtensionsAndCuspForms (P : ∀ (F L : Fld) [NumberField F] [NumberField L], F ≤ L → CF F → Prop) : Prop :=
  ∀ (F L : Fld) [NumberField F] [NumberField L] (h : F ≤ L) (π : CF F), 𝒞 F → π.rk = 2 → π.f.Unitary → P F L h π
def BaseChangeDatumOrCharacterSum : Prop := (ForExtensionsAndCuspForms 𝒞) fun F L _ _ h π => ∃ (N : Fld) (_ : NumberField N) (R : Finset (AutomorphicTensorProduct.Pl F)), GalOver F N ∧ (∀ v, v ∈ R ↔ ¬ SphI {π} v) ∧
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [NumberField (L ⊔ k : Fld)] (h' : F ≤ k) n, SolubleTowers.PrimeCyclicTowerLe n F k →
    (∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ R → Dec P ⊓ Gal k ≤ Gal N) → ∃ A : Isob k, IsBaseChangeExactAbove h' π (SphI {π}) A ∧
      ((∃ D : Dat k, A = {D.π} ∧ ∀ v ∈ D.Sig, und h' v ∈ R ∧ SplitIn (le_sup_right : k ≤ L ⊔ k) v) ∨ ∀ a ∈ A, a.rk = 1)
def BaseChangeFamily₂ : Prop := (ForExtensionsAndCuspForms 𝒞) fun _ _ _ _ h π => ∀ G, TowersExistForFiniteSubsets π G → HasBaseChangeTowerFamily h π G
def BaseChangeExistsGoodSet : Prop := (ForExtensionsAndCuspForms 𝒞) fun _ _ _ _ h π => ∀ G, GdS π G → TowersExistForFiniteSubsets π G → ∃ A, IsBaseChangeExactAbove h π G A
def BCw : Prop := (ForExtensionsAndCuspForms 𝒞) fun F _ _ _ h π => ∀ (F₀ : Fld) [NumberField F₀] (h₀ : F₀ ≤ F), IsTotallyReal F₀ → ∃ A, IsBaseChangeExactAbove h π (SphericalOverPlace h₀ π) A
def BCs : Prop := (ForExtensionsAndCuspForms 𝒞) fun _ _ _ _ h π => ∃ A, IsBaseChangeExactAbove h π (SphI {π}) A
def FunctionalEquationsAllExtensions : Prop := ForTotallyComplexInClass 𝒞 fun k _ _ => ∀ n, CyclicBaseChange.E.CharactersOverExtension.NCa k n
structure Use : Prop where
  up : AdmissibleClasses.Q.Up 𝒞
  bct : CyclicBaseChange.C.BCt 𝒞
  tp : ForTotallyComplexInClass 𝒞 fun k _ _ => SolubleTowers.N.TPx k
  xc : Cyc fun k k' _ _ _ _ _ _ C => 𝒞 k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → SolubleTowers.N.IsExactBaseChange₂ k' A A'
  del : ForTotallyComplexInClass 𝒞 fun k _ _ => ∀ π : CF k, π.f.Unitary → (∃ v, ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (localComponentClass π.f v), Ex c 0) → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}
  rk2 : ForTotallyComplexInClass 𝒞 fun k _ _ => ∀ π : CF k, π.f.Unitary → π.rk = 2 → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}
  t4 : ForTotallyComplexInClass 𝒞 fun k _ _ => ∀ π : AutomorphicRepresentationsGL.UC k, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
def B1 : Prop := SpectralSidesAgree₃ 𝒞 ∧ FunctionalEquationsAllExtensions 𝒞 ∧ BaseChangeToSplitExtension 𝒞 ∧ BaseChangeDatumOrCharacterSum 𝒞 ∧ BCw 𝒞 ∧ BCs 𝒞
theorem adm_eq : SpectralSidesAgree₃ SolubleTowers.Adm = TotallyComplexBase.SpectralSidesAgree ∧ BaseChangeToSplitExtension SolubleTowers.Adm = TotallyComplexBase.SplittingBaseChange ∧ TraceComparisonConclusion SolubleTowers.Adm = TotallyComplexBase.TopLevelHypothesis ∧ S.TotallyComplexImplications.GoodPairsOverClass.UnitaryCuspTemperedness SolubleTowers.Adm = S.TotallyComplexImplications.Temperedness ∧
    S.TotallyComplexImplications.GoodPairsOverClass.TripleProductLFunction₃ SolubleTowers.Adm = S.TotallyComplexImplications.TripleProductLFunction ∧ BaseChangeDatumOrCharacterSum SolubleTowers.Adm = TotallyComplexBase.BaseChangeDatumOrCharacters ∧ BCw SolubleTowers.Adm = TotallyComplexBase.BCw ∧ BCs SolubleTowers.Adm = TotallyComplexBase.BCs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass
namespace AdmissibleClasses.P
open AdmissibleClasses.Q CyclicBaseChange.E.TotallyComplexBase.GL2BaseChangeOverClass
def BaseChangeOfClassHypotheses : Prop := ∀ 𝒞, Use 𝒞 → B1 𝒞
def ClassHypothesesOfExactLifts : Prop := TowerBaseChange → Up IsRestrictedIterationField → ExactTensorProductOnClass → ExactCyclicLiftOnClass → DelG → LowRankTemperedOnClass → Use IsRestrictedIterationField
def RamanujanAeRankLeSixSelfDualSeven : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K], IsIterationField K → ∀ π : AutomorphicRepresentationsGL.UC K, π.1.1 ≤ 6 ∨ (π.1.1 = 7 ∧ ∃ χ : AutomorphicRepresentationsGL.UC K, χ.1.1 = 1 ∧
  ∀ᶠ v in cofinite, ∃ c, AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp χ} v = {c} ∧ (AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v).map (fun z => c * z⁻¹) = AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v) →
  CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π}
end AdmissibleClasses.P
