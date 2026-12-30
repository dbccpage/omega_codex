import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.LatticeEndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

def MinimalRankIdempotent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∃ (rh c0 : ℕ) (e ep : SourceLatticeEndFamily Md) (ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv), MinData Md Mv e ep ev exponentialPolynomialValue c0 ∧
      (∀ c', ∃ C, c' ≤ C ∧ MinBound Md Mv e ep ev exponentialPolynomialValue rh C c') ∧
      ∀ ka, ∃ wep : List (Idx X.J X.t → ℕ), wep ≠ [] ∧ (∀ l ∈ wep, ∀ idx, l idx < qq X) ∧ (∀ j, ActsAsScaledRankOneIdempotent Mv ka c0 wep j) ∧
      ∀ u : List (LetterTuple X), HasSourceDigitLetters u wep → ∀ κ ≤ ka, (∀ x : Md.L κ, (ep κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
        ∀ j (x : Mv.L κ), (exponentialPolynomialValue j κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j)) x

def ConjugateIdempotentWords : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∃ (c : ℕ) (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv), ConjData Md Mv c ej ejv ∧
      ∀ ka, ∃ wj : Fin X.J → List (Idx X.J X.t → ℕ), (∀ j, wj j ≠ []) ∧ (∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) ∧
      (∀ j, ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (DigitBackgroundSet.prj j' l)) ∧
      (∀ j, DigitWordLettersInG X ((wj j).map (DigitBackgroundSet.prj j))) ∧ (∀ j, IdemAt Mv ka ((wj j).map (DigitBackgroundSet.prj j))) ∧
      ∀ j (u : List (LetterTuple X)), HasSourceDigitLetters u (wj j) → ∀ κ ≤ ka, (∀ x : Md.L κ, (ej j κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
        ∀ j' (x : Mv.L κ), (ejv j j' κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j')) x

def PatternValuationBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∀ (c0 : ℕ) (e ep : SourceLatticeEndFamily Md) (ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv), MinData Md Mv e ep ev exponentialPolynomialValue c0 →
    ∀ (c : ℕ) (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv), ConjData Md Mv c ej ejv →
    ∀ m ka, c < m → m < ka → c + X.J * c0 < ka →
    ∀ (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ)),
      wep ≠ [] → (∀ j, wj j ≠ []) → ((∀ l ∈ wep, ∀ idx, l idx < qq X) ∧ (∀ j, ActsAsScaledRankOneIdempotent Mv ka c0 wep j) ∧
      ∀ u : List (LetterTuple X), HasSourceDigitLetters u wep → ∀ κ ≤ ka, (∀ x : Md.L κ, (ep κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
        ∀ j (x : Mv.L κ), (exponentialPolynomialValue j κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j)) x) → ((∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) ∧
      (∀ j, ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (DigitBackgroundSet.prj j' l)) ∧
      (∀ j, DigitWordLettersInG X ((wj j).map (DigitBackgroundSet.prj j))) ∧ (∀ j, IdemAt Mv ka ((wj j).map (DigitBackgroundSet.prj j))) ∧
      ∀ j (u : List (LetterTuple X)), HasSourceDigitLetters u (wj j) → ∀ κ ≤ ka, (∀ x : Md.L κ, (ej j κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
        ∀ j' (x : Mv.L κ), (ejv j j' κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j')) x) →
      ∀ f1 ga0 : List (Fin 3 → ℕ), (∀ l ∈ f1, ∀ w, l w < qq X) → (∀ l ∈ ga0, ∀ w, l w < qq X) →
        DigitWordLettersInG X ga0 → IsRankOneIdempotentWord Mv ka f1 → TgtBlk Mv ka m f1 (ga0 ++ f1) (fun j => (wj j).map (DigitBackgroundSet.prj j)) →
      ∀ n₀, ka ≤ n₀ → ∀ (N i : ℕ) (d : ℕ → Fin 3 → ℕ) (ta : ℕ) (cc : Fin X.J → ℕ), 1 ≤ N →
        IsWordPattern X wep wj f1 (ga0 ++ f1) n₀ N i d ta cc →
      ∃ (kk : Fin X.J → SourceLatticeEndFamily Md) (kv : Fin X.J → TargetLatticeEndFamily X Mv) (g g' : SourceLatticeEndFamily Md) (gv g'v : TargetLatticeEndFamily X Mv),
        CutOf Md Mv e ep ev exponentialPolynomialValue ej ejv ka (uW X i.factorial d) wep wj kk kv g gv ∧
        FFm Md Mv Set.univ g' g'v ∧ (∀ κ, g κ = e κ * g' κ * ep κ) ∧
        (∀ j κ, gv j κ = ev j κ * g'v j κ * exponentialPolynomialValue j κ) ∧ ∀ j, MuLe Mv ev gv j ka (c + X.J * c0)

def TracePowerSwap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∀ (c0 : ℕ) (e ep : SourceLatticeEndFamily Md) (ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv), MinData Md Mv e ep ev exponentialPolynomialValue c0 →
    ∀ (c : ℕ) (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv), ConjData Md Mv c ej ejv →
    ∀ ka (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ)),
      ((∀ l ∈ wep, ∀ idx, l idx < qq X) ∧ (∀ j, ActsAsScaledRankOneIdempotent Mv ka c0 wep j) ∧
      ∀ u : List (LetterTuple X), HasSourceDigitLetters u wep → ∀ κ ≤ ka, (∀ x : Md.L κ, (ep κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
        ∀ j (x : Mv.L κ), (exponentialPolynomialValue j κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j)) x) → ((∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) ∧
      (∀ j, ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (DigitBackgroundSet.prj j' l)) ∧
      (∀ j, DigitWordLettersInG X ((wj j).map (DigitBackgroundSet.prj j))) ∧ (∀ j, IdemAt Mv ka ((wj j).map (DigitBackgroundSet.prj j))) ∧
      ∀ j (u : List (LetterTuple X)), HasSourceDigitLetters u (wj j) → ∀ κ ≤ ka, (∀ x : Md.L κ, (ej j κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
        ∀ j' (x : Mv.L κ), (ejv j j' κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j')) x) →
    ∀ (l : List (Idx X.J X.t → ℕ)) (kk : Fin X.J → SourceLatticeEndFamily Md) (kv : Fin X.J → TargetLatticeEndFamily X Mv)
      (g : SourceLatticeEndFamily Md) (gv : TargetLatticeEndFamily X Mv), CutOf Md Mv e ep ev exponentialPolynomialValue ej ejv ka l wep wj kk kv g gv →
    ∀ u : List (LetterTuple X), HasSourceDigitLetters u l → ∀ m', 1 ≤ m' → ∀ hst : ∀ x ∈ Md.L ka, (Md.ModelWordOperator ka u ^ m') x ∈ Md.L ka,
      LinearMap.trace _ _ ((Md.ModelWordOperator ka u ^ m').restrict hst) = LinearMap.trace _ _ ((g ka) ^ m')

end WordOperatorStatements
end G
end PadicSections
