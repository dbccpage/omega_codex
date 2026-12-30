import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Part04
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.EigenvalueFamilies
import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.RamifiedWittVectors
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.EigenformOrthogonality
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.CharacterPowers
namespace PadicSections.G.FunctionFieldLanglands
open B2 Cv
def ExponentialSumFacts : Prop := E1 ∧ E3 ∧ E4 ∧ E5 ∧ Rec ∧ NewtonPowerSumsBoundRoots ∧ Gram ∧ Rts ∧ Cls4 ∧ LocalSystemEquidistribution.Lan
def CurveSystemFacts : Prop := HCh ∧ HAv ∧ MergeForAll ∧ ConjugateInductionRestriction ∧ SumOfTwistedInductions ∧ SimpleSystemTraceIndependence ∧ OrthogonalityOnCurve ∧ WeakChebotarevFunctionField ∧ LocalSystemEquidistribution.Lin ∧ LocalSystemEquidistribution.CurveAsChartDictionary
def CuspFormHypothesesConjunction : Prop := DoubleCosetMass.M0 ∧ DoubleCosetMass.MassUnfolding ∧ DoubleCosetMass.MassLevelChange ∧ DoubleCosetMass.MassHeckeAdjoint ∧ G0 ∧ G1 ∧ B0 ∧ C0 ∧ B2.RiemannRochForAdelicFamily ∧ CuspFormDualInvolution ∧ CuspFormsFiniteSupport ∧ Four ∧ WhittakerFunctionUniqueness₂ ∧ UnipotentQuotientVolume ∧ PoincareSeriesUnfolding ∧ LocalZetaHeckeIdentity ∧ ShintaniFormulaPlacewise ∧ FormDeterminedByMirabolicWhittaker ∧ FiniteCuspDataOfLevel ∧ CuspFormTwistsAndAdjoints ∧ CuspFormOrthogonalUnlessDual ∧ HeckeEigensystemProperty ∧ ScL ∧ Irr ∧ Irr1 ∧ HoweMeanOnPartOfBadSet ∧ LevelOffBadSetForLocalGroups ∧ WhittakerChangeOfValues ∧
  EulerProductLogDerivative₂ ∧ EulerProductRankinSelbergExpansion ∧ ThetaSeriesUnfolding ∧ ThetaSeriesTransformation ∧ R0 ∧ R3 ∧ RankinSelbergZerosPolesLocation ∧ RayCharacterTwistNoSelfTwist ∧ Diag ∧ Howe ∧ ScC ∧ GodementJacquetPoisson
def LocalAlgebraFacts : Prop := Lo.IwasawaCartanDecomposition ∧ Lo.ZMu ∧ Lo.Pieri ∧ Lo.HoweSubgroupProperties ∧ Lo.IwL ∧ Lo.Chain ∧ Lo.LineStabilizerInvariantVanishing ∧ Lo.RationalMatrixFunctionalEquation ∧ Lo.NoPole ∧ SymmetricFunctionAlgebra.SchurFunctionExistsUnique ∧ SymmetricFunctionAlgebra.Cauchy
def CharacterFacts : Prop := ProductFormulaTraceTheory.Rec ∧ ProductFormulaTraceTheory.ArtinSchreierExistence ∧ ProductFormulaTraceTheory.HMu ∧ ProductFormulaTraceTheory.HFm
def InducedMatrixStatement : Prop := ∀ (G R : Type) [Group G] [CommRing R] (H : Subgroup G) [H.FiniteIndex] d (f : ProductFormulaTraceTheory.MatrixValuedFunction G R d), ProductFormulaTraceTheory.IsMultiplicativeOn₄ H f → ∃ U : G →* GL (Fin (H.index * d)) R,
  (∀ g, (∀ x, x⁻¹ * g * x ∈ H ∧ f (x⁻¹ * g * x) = 1) → U g = 1) ∧ ∀ g : (⊤ : Subgroup G), (U g).val.charpolyRev = ProductFormulaTraceTheory.ik H ⊤ (ProductFormulaTraceTheory.k1 f) g
def OmC : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : HR.Qb →+* PadicAlgCl l) (i : HR.Qb →+* ℂ), ∃ e : PadicAlgCl l ≃+* ℂ, ∀ x, e (j x) = i x
def FunctionalEquationFrameExists := All fun l _ ka K _ _ _ C _ S _ sq => ∀ (W : Sys C l S) (k : ℕ) (v : P ka K), W.c = 1 → W.d = k + 2 → (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite →
  v.1 ∉ S → v.deg.Prime → W.d < v.deg → ∃ F : Cv.AdditiveCharacterFrame ka K (PadicAlgCl l), F.IsAdmissibleAdditiveCharacterFrame ∧ F.v = v ∧ F.sq = sq ∧ (∀ x, x ∈ F.S ↔ x.1 ∈ S) ∧ HasRankAndHeckeDeterminant F (k + 2) (W.sat ka) ∧ FunctionalEquationHypothesis₂ F (W.sat ka) k
def J4w : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → VirtualProductForAll → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → CuspidalPointCountForAll → SpanForAll
def J4z : Prop := ExponentialSumFacts → CurveSystemFacts → ZeroConditionForAll
def J4m : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → VirtualProductForAll → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → SupercuspidalPointCountForAll → SpanForAll → HMono
def J4s : Prop := ExponentialSumFacts → CurveSystemFacts → TestCharactersExist → BaseChangeForAll → CuspidalClosureForAll → HMono → GaloisSupercuspidalForAll false
def J4a : Prop := OmC → CurveSystemFacts → CuspFormHypothesesConjunction → LocalAlgebraFacts → CharacterFacts → RankinSelbergForAll → ProductFormulaForAll → HAllP
def J4t : Prop := HAllP → GaloisSupercuspidalForAll false → GaloisSupercuspidalForAll true
def J6a : Prop := CuspFormHypothesesConjunction → LocalAlgebraFacts → MultivariableSenOperator ∧ WhittakerSumInvariance ∧ ProPSurfaceGroupDuality ∧ W8 ∧ FiniteSpacesSmallRoots ∧ GodementJacquetCoefficient ∧ WhittakerUnfolding
def ConverseTheoremTwists : Prop := CuspFormHypothesesConjunction → LocalAlgebraFacts → WhittakerSumInvariance → W8 → FiniteSpacesSmallRoots → GodementJacquetCoefficient → WhittakerUnfolding → CoprimeFunctionalEquationStep
def J6c : Prop := CuspFormHypothesesConjunction → MultivariableSenOperator → WhittakerSumInvariance → ProPSurfaceGroupDuality → AbelRelationTateTwists
def J6d : Prop := OmC → CurveSystemFacts → CuspFormHypothesesConjunction → LocalAlgebraFacts → CharacterFacts → ProductFormulaForAll → GaloisSupercuspidalForAll true → FiniteSpacesSmallRoots → GodementJacquetCoefficient → FunctionalEquationFrameExists
def J6e : Prop := OmC → CharacterFacts → CSup → FunctionalEquationFrameExists → CoprimeFunctionalEquationStep → AbelRelationTateTwists → ConverseTheoremForAll
def J9a : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → HOrth2 → CuspidalClosureForAll → SpanForAll → ConverseTheoremForAll → HOne
def J9b : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → VirtualProductForAll → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → CuspidalPointCountForAll → SpanForAll → ZeroConditionForAll → HOne → IsotypicSumOnSquare
def J9c : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → LocalSystemEquidistribution.RealC → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → SpanForAll → HOne → HAllP → LanglandsCorrespondenceForAll
def J7 : Prop := DworkTheory.D2 → DworkTheory.D3 → DworkTheory.D4 → HDw
def J8a : Prop := CurveSystemFacts → RationalPointSumClosure → IsotypicSumOnSquare → TestCharactersExist → HCof
def J8b : Prop := ExponentialSumFacts → CurveSystemFacts → HDw → Key → QuotientForAll
def J8c : Prop := ExponentialSumFacts → CurveSystemFacts → ProductFormulaTraceTheory.B1 → InducedMatrixStatement → DescentForAll
def J8d : Prop := ExponentialSumFacts → CurveSystemFacts → ProductFormulaTraceTheory.FieldOfCoverExists → InducedMatrixStatement → CharpolyFactorPow → HCof → QuotientForAll → DescentForAll → URv
theorem join (ke : ExponentialSumFacts) (ks : CurveSystemFacts) (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (kc : CharacterFacts) (pr : VirtualProductForAll) (bg : TestCharactersExist) (rs : RankinSelbergForAll) (o2 : HOrth2) (cl : CuspidalClosureForAll) (cs : CSup) (cp : CuspidalPointCountForAll) (cn : SupercuspidalPointCountForAll) (bc : BaseChangeForAll) (pf : ProductFormulaForAll)
    (d2 : DworkTheory.D2) (d3 : DworkTheory.D3) (d4 : DworkTheory.D4) (ky : Key) (oc : OmC) (br : ProductFormulaTraceTheory.B1) (di : ProductFormulaTraceTheory.FieldOfCoverExists) (im : InducedMatrixStatement) (rk : RationalPointSumClosure) (pw : CharpolyFactorPow) (rc : LocalSystemEquidistribution.RealC)
    (a : J4w) (b : J4z) (c : J4m) (d : J4s) (e : J4a) (f : J4t) (g : J6a) (h : ConverseTheoremTwists) (i : J6c) (j : J6d) (k : J6e) (l : J9a) (m : J9b) (n : J9c)
    (o : J7) (p : J8a) (q : J8b) (r : J8c) (s : J8d) : URv ∧ LanglandsCorrespondenceForAll := by
  have sp := a oc ke ks pr rs o2 cl cp
  have ap := e oc ks kf kl kc rs pf
  have gt := f ap (d ke ks bg bc cl (c oc ke ks pr rs o2 cl cn sp))
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := g kf kl
  have cv := k oc kc cs (j oc ks kf kl kc pf gt w5 w6) (h kf kl w2 w4 w5 w6 w7) (i kf w1 w2 w3)
  have on := l oc ke ks o2 cl sp cv
  exact ⟨s ke ks di im pw (p ks rk (m oc ke ks pr rs o2 cl cp sp (b ke ks) on) bg) (q ke ks (o d2 d3 d4) ky) (r ke ks br im), n oc ke ks rc rs o2 cl sp on ap⟩
end PadicSections.G.FunctionFieldLanglands
