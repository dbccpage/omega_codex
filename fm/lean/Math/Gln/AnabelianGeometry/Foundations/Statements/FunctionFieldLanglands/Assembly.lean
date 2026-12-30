import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
open HE HR B2 Cv
section
variable {K : Type} [Field K] (l : ℕ) [Fact l.Prime] (ka : Type) [Field ka] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (sq : PadicAlgCl l)
def UniformProductFormula : Prop := ∃ m₀ : Sys C l S → ℕ, ∀ (Rr : Finset (P ka K)) (σ : Sys C l {V | ∃ x ∈ Rr, x.1 = V}), Rr.Nonempty → (∃ V : P ka K, V.1 ∈ S) → (∀ x ∈ Rr, x.1 ∉ S) → σ.c = 1 →
  ∃ (a : P ka K → ℤ) (Y Y' : Sat ka K (PadicAlgCl l)), (∀ x ∈ Rr, (Y x).card ≤ σ.d ∧ (Y' x).card ≤ σ.d ∧ ((Y x).card = σ.d →
      Y x = σ.sat ka x ∧ ∀ s, below s = x.1 → ∀ g : ConstantExtensionFixingSubgroup C σ.c, InertAt (g : GK K) s → σ.ρ g = 1)) ∧
    ∀ W : Sys C l S, W.c = 1 → ∀ m, m₀ W ≤ m → ∀ ch D, IsArtinSchreierCharacter l ka C S m ch D → ∃ B₀ Bw Bd : Multiset (PadicAlgCl l),
      ((σ.sat ka).mul (ch.sat ka)).IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) B₀ 0 ∧
      ((σ.sat ka).mul ((ch.sat ka).mul (W.sat ka))).IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) Bw 0 ∧
      ((σ.sat ka).mul ((ch.sat ka).mul (W.sat ka))).inv.IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) Bd 0 ∧ Bw.card = W.d * B₀.card ∧
      loc l ka Rr (Y.mul ((ch.sat ka).mul (W.sat ka))) ∣ (Bw.map fun b => 1 - Polynomial.C b * X).prod ∧ (∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x) ∧
      Bw.prod = B₀.prod ^ W.d * (D.prod fun x n => (W.sat ka x).prod ^ (σ.d * n)) * ∏ x ∈ Rr, (W.sat ka x).prod ^ a x ∧
      (Bw.map fun b => 1 - Polynomial.C b * X).prod * loc l ka Rr (Y'.mul ((ch.sat ka).mul (W.sat ka))) =
        (Bd.map fun b => 1 - Polynomial.C (sq ^ 2 / b) * X).prod * loc l ka Rr (Y.mul ((ch.sat ka).mul (W.sat ka)))
end
def UniformProductFormulaForAll := All fun l _ ka _ _ _ _ C _ S _ sq => UniformProductFormula l ka C S sq
theorem productFormulaForAll_of (h : UniformProductFormulaForAll) : ProductFormulaForAll := by
  intro l _ ka K _ _ _ C _ S j sq h1 h2 h3 Rr σ a1 a2 a3 a4
  obtain ⟨m₀, hm⟩ := h l ka K C S j sq h1 h2 h3
  obtain ⟨a, Y, Y', hY, hW⟩ := hm Rr σ a1 a2 a3 a4
  exact ⟨a, Y, Y', hY, fun W hc => ⟨m₀ W, hW W hc⟩⟩
def FunctionalEquationFrameImplication : Prop := OmC → CurveSystemFacts → CuspFormHypothesesConjunction → LocalAlgebraFacts → CharacterFacts → UniformProductFormulaForAll → GaloisSupercuspidalForAll true → FiniteSpacesSmallRoots → GodementJacquetCoefficient → FunctionalEquationFrameExists
theorem join2 (ke : ExponentialSumFacts) (ks : CurveSystemFacts) (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (kc : CharacterFacts) (pr : VirtualProductForAll) (bg : TestCharactersExist) (rs : RankinSelbergForAll) (o2 : HOrth2) (cl : CuspidalClosureForAll) (cs : CSup) (cp : CuspidalPointCountForAll) (cn : SupercuspidalPointCountForAll) (bc : BaseChangeForAll) (pf : UniformProductFormulaForAll)
    (d2 : DworkTheory.D2) (d3 : DworkTheory.D3) (d4 : DworkTheory.D4) (ky : Key) (oc : OmC) (br : ProductFormulaTraceTheory.B1) (di : ProductFormulaTraceTheory.FieldOfCoverExists) (im : InducedMatrixStatement) (rk : RationalPointSumClosure) (pw : CharpolyFactorPow) (rc : LocalSystemEquidistribution.RealC)
    (a : J4w) (b : J4z) (c : J4m) (d : J4s) (e : J4a) (f : J4t) (g : J6a) (h : ConverseTheoremTwists) (i : J6c) (j : FunctionalEquationFrameImplication) (k : J6e) (l : J9a) (m : J9b) (n : J9c)
    (o : J7) (p : J8a) (q : J8b) (r : J8c) (s : J8d) : URv ∧ LanglandsCorrespondenceForAll := by
  have sp := a oc ke ks pr rs o2 cl cp
  have ap := e oc ks kf kl kc rs (productFormulaForAll_of pf)
  have gt := f ap (d ke ks bg bc cl (c oc ke ks pr rs o2 cl cn sp))
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := g kf kl
  have cv := k oc kc cs (j oc ks kf kl kc pf gt w5 w6) (h kf kl w2 w4 w5 w6 w7) (i kf w1 w2 w3)
  have on := l oc ke ks o2 cl sp cv
  exact ⟨s ke ks di im pw (p ks rk (m oc ke ks pr rs o2 cl cp sp (b ke ks) on) bg) (q ke ks (o d2 d3 d4) ky) (r ke ks br im), n oc ke ks rc rs o2 cl sp on ap⟩
end PadicSections.G.FunctionFieldLanglands
