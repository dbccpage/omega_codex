import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Assembly
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR B2 Cv
def HOne1 := All fun l _ ka K _ _ _ C _ S _ sq => ∀ W : Sys C l S, W.Simple → W.c = 1 → (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite → ∀ v : P ka K, v.1 ∉ S → v.deg.Prime → W.d < v.deg →
  Cusp W.d sq (insert v.1 S) (W.sat ka) ∧ ∃ S' : ValuationSubringSet K, S'.Finite ∧ ∀ (io : PadicAlgCl l →+* ℂ) (V : P ka K), V.1 ∉ S' → ∀ a ∈ W.sat ka V, ‖io a‖ = 1
def FrobeniusStableSystemExtends := All fun l _ _ _ _ _ _ C _ S _ _ => ∀ (T T' : Sys C l S) (b : ℕ), T.Simple → T'.c = T.c → T.GeoEq T' → (∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, T'.ev n z = T.ev n (th C b z)) →
  ∃ T₀ : Sys C l S, T₀.Simple ∧ T.GeoEq T₀ ∧ T₀.c = Nat.gcd b T.c
def FinExt : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : ℕ), ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧ ∀ x : PadicAlgCl p, (minpoly ℚ_[p] x).natDegree ≤ D → x ∈ E
def AlgebraicOfNormOneEmbeddings : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : HR.Qb →+* PadicAlgCl l) (x : PadicAlgCl l), (∀ io : PadicAlgCl l →+* ℂ, ‖io x‖ = 1) → x ∈ j.range
def ConverseTheoremImplication : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → HOrth2 → CuspidalClosureForAll → SpanForAll → ConverseTheoremForAll → HOne1
def IsomorphismImplication : Prop := OmC → ExponentialSumFacts → CurveSystemFacts → VirtualProductForAll → RankinSelbergForAll → HOrth2 → CuspidalClosureForAll → CuspidalPointCountForAll → SpanForAll → ZeroConditionForAll → HOne1 → IsotypicSumOnSquare
def BoundedDegreeExtensionImplication : Prop := FrobeniusStableSystemExtends → J9a
theorem joinU (ke : ExponentialSumFacts) (ks : CurveSystemFacts) (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (kc : CharacterFacts) (pr : VirtualProductForAll) (bg : TestCharactersExist) (rs : RankinSelbergForAll) (o2 : HOrth2) (cl : CuspidalClosureForAll) (cs : CSup) (cp : CuspidalPointCountForAll) (cn : SupercuspidalPointCountForAll) (bc : BaseChangeForAll) (pf : UniformProductFormulaForAll)
    (d2 : DworkTheory.D2) (d3 : DworkTheory.D3) (d4 : DworkTheory.D4) (ky : Key) (oc : OmC) (br : ProductFormulaTraceTheory.B1) (di : ProductFormulaTraceTheory.FieldOfCoverExists) (im : InducedMatrixStatement) (rk : RationalPointSumClosure) (pw : CharpolyFactorPow)
    (a : J4w) (b : J4z) (c : J4m) (d : J4s) (e : J4a) (f : J4t) (g : J6a) (h : ConverseTheoremTwists) (i : J6c) (j : FunctionalEquationFrameImplication) (k : J6e) (l : ConverseTheoremImplication) (m : IsomorphismImplication)
    (o : J7) (p : J8a) (q : J8b) (r : J8c) (s : J8d) : URv ∧ SpanForAll ∧ ConverseTheoremForAll ∧ HAllP := by
  have sp := a oc ke ks pr rs o2 cl cp
  have ap := e oc ks kf kl kc rs (productFormulaForAll_of pf)
  have gt := f ap (d ke ks bg bc cl (c oc ke ks pr rs o2 cl cn sp))
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := g kf kl
  have cv := k oc kc cs (j oc ks kf kl kc pf gt w5 w6) (h kf kl w2 w4 w5 w6 w7) (i kf w1 w2 w3)
  have on := l oc ke ks o2 cl sp cv
  exact ⟨s ke ks di im pw (p ks rk (m oc ke ks pr rs o2 cl cp sp (b ke ks) on) bg) (q ke ks (o d2 d3 d4) ky) (r ke ks br im), sp, cv, ap⟩
theorem langlandsCorrespondenceForAll_of (oc : OmC) (ke : ExponentialSumFacts) (ks : CurveSystemFacts) (xe : FrobeniusStableSystemExtends) (rc : LocalSystemEquidistribution.RealC) (rs : RankinSelbergForAll) (o2 : HOrth2) (cl : CuspidalClosureForAll) (sp : SpanForAll) (cv : ConverseTheoremForAll) (ap : HAllP) (l : BoundedDegreeExtensionImplication) (n : J9c) : LanglandsCorrespondenceForAll :=
  n oc ke ks rc rs o2 cl sp (l xe oc ke ks o2 cl sp cv) ap
end PadicSections.G.FunctionFieldLanglands
