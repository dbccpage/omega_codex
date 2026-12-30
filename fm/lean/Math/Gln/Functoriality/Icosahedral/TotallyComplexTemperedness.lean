import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TotallyComplexBase
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def ForAllTotallyComplexAdmissible (P : ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k], SolubleTowers.Adm k → P k
def SpectralSidesAgree : Prop := ForAllTotallyComplexAdmissible fun k _ _ => ∀ (D : Dat k) (n : ℕ) (T : Top k n) (μ : Measure (G k n)) E, 2 ≤ n → D.Sig ⊆ T.S' →
  T.v₂ ∉ D.Sig → T.v₃ ∉ D.Sig → (∀ v ∈ D.Sig, Mono D.C (T.F v) ∧ Mono D.C.dual (Fdv (T.F v))) →
  (∃ u ∈ T.S', u ∉ D.Sig ∧ u ≠ T.v₂ ∧ u ≠ T.v₃ ∧ Mono D.C (T.F u) ∧ Mono D.C.dual (Fdv (T.F u))) → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ E →
  SumTOriginalVariables D.C μ E T.f = SumTOriginalVariables D.C.dual μ E (DualTestFunction T.f)
def SplittingBaseChange : Prop := ForAllTotallyComplexAdmissible fun k _ _ => ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L), (∀ v ∈ D.Sig, SplitIn h v) →
  ∃ A : Isob L, AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧ (∀ w, und h w ∉ D.Sig → SphI A w ∧ satI A w = (satI {D.π} (und h w)).map (· ^ fd h w)) ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {D.π} (φ.comp (incl h))
def TopLevelHypothesis : Prop := GeometricSide → SpectralSidesAgree → ForAllTotallyComplexAdmissible fun k _ _ => ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L) (S : Finset (AutomorphicTensorProduct.Pl k)),
  2 ≤ k.relfinrank L → D.Sig ⊆ S → (∃ u ∈ S, u ∉ D.Sig) → (∀ v ∈ S, SplitIn h v) →
  (∀ j < k.relfinrank L, VoronoiFormula D.C S j ∧ VoronoiFormula D.C.dual S j) → TopLevelIdentityConsequence h D.C S
def IntegralExponentsForceTempered₂ : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), SolubleTowers.HasTensorProducts h → ∀ ex : CF K → Multiset ℝ, CyclicBaseChange.Inv ex →
  ∀ π : CF K, π.f.Unitary → CyclicBaseChange.Cong 1 (ex π) → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}
def ExponentsAdditiveOverCMTowers : Prop := ∀ (k : Fld) [NumberField k], SolubleTowers.IsTowerOverCMField k → ∀ v : AutomorphicTensorProduct.Pl k, CyclicBaseChange.Inv (CyclicBaseChange.exF v)
def SupercuspidalSupportImpliesTempered : Prop := ∀ (k : Fld) [NumberField k], SolubleTowers.Adm k → ∀ π : CF k, π.f.Unitary →
  (∃ v, ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (localComponentClass π.f v), Ex c 0) → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}
end CyclicBaseChange.E.TotallyComplexBase
namespace CyclicBaseChange.E.S.TotallyComplexImplications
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
open CyclicBaseChange.E.TotallyComplexBase (ForAllTotallyComplexAdmissible)
def Temperedness : Prop := ForAllTotallyComplexAdmissible fun k _ _ => (∀ D : Dat k, ∃ z, HasCharacterExponents D z) ∧ ∀ (n : ℕ) (hn : 0 < n) (π : Cusp k (Fin n)) v, π.Unitary → Cen π.1 0 →
  AutomorphicRepresentationsGL.SCusp (π.loc v) → Tm π hn
def TripleProductLFunction : Prop := ForAllTotallyComplexAdmissible fun k _ _ => ∀ (D : Dat k) z u (n : ℕ) (hn : 0 < n) (σ τ : Cusp k (Fin n)) P Pd ε e₁ u₁ l y e₂ u₂ l' y', HasCharacterExponents D z →
  u ∉ D.Sig → Tm σ hn → Tm τ hn → Ok D z u σ τ → IsLocalFactorData σ τ P Pd ε → RankinSelbergTheory.Ind σ e₁ u₁ l y → RankinSelbergTheory.Ind τ e₂ u₂ l' y' →
  (∀ v a, (y v a).re = 0 ∧ (y' v a).re = 0) → ∃ (f g : ℂ → ℂ) (x : ℝ), Hol f ∧ Hol g ∧
    (∀ s : ℂ, x < s.re → ∃ a₁ a₂ b₁ b₂, HasShiftedEulerProduct P (z 0) s a₁ ∧ HasShiftedEulerProduct P (z 1) s a₂ ∧ HasShiftedEulerProduct Pd (-z 0) s b₁ ∧ HasShiftedEulerProduct Pd (-z 1) s b₂ ∧
      f s = a₁ * a₂ ∧ g s = b₁ * b₂) ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 →
    f s = gI l l' y y' (D.l 0) (D.t 0) s * gI l l' y y' (D.l 1) (D.t 1) s * ((∏ᶠ v, ε v (s + z 0 v)) * ∏ᶠ v, ε v (s + z 1 v)) * g (1 - s)
def QuadraticGoodPairs : Prop := ForAllTotallyComplexAdmissible fun k _ _ => ∀ (D : Dat k) z u (n : ℕ) (hn : 0 < n) (σ τ : Cusp k (Fin n)) (μ : Measure (G k n)) E κ
  (P₁ P₂ : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) Φ₁ Φ₂, HasCharacterExponents D z → u ∉ D.Sig → Tm σ hn → Tm τ hn → Ok D z u σ τ → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ E → Kap κ →
  AdmΦ Φ₁ → AdmΦ Φ₂ → ∀ φ₁ φ₁' φ₂ φ₂', IsPureWithGoodArchFactor true σ φ₁ → IsPureWithGoodArchFactor false τ φ₁' → IsPureWithGoodArchFactor true σ φ₂ → IsPureWithGoodArchFactor false τ φ₂' →
  FourVectorIdentity D.C μ E κ φ₁ φ₁' φ₂ φ₂' (RankinSelbergTheory.pureTensor₃ P₁ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₁)) (RankinSelbergTheory.pureTensor₃ P₂ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₂))
end CyclicBaseChange.E.S.TotallyComplexImplications
namespace CyclicBaseChange.E.TotallyComplexBase
def SpecOf : Prop := S.TotallyComplexImplications.Temperedness → S.TotallyComplexImplications.TripleProductLFunction → SpectralSidesAgree
def CoreOf : Prop := SpectralSidesAgree → SplittingBaseChange
def DelOf : Prop := IntegralExponentsForceTempered₂ → ExponentsAdditiveOverCMTowers → SupercuspidalSupportImpliesTempered
def TemperednessOf : Prop := SupercuspidalSupportImpliesTempered → S.TotallyComplexImplications.Temperedness
end CyclicBaseChange.E.TotallyComplexBase
