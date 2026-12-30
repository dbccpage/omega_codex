import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceStatements
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.PatternPositions
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.DigitLetterLifts

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet BlockPositionFacts DigitLetterLifts

def SingleStreamValuationBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → ∀ hAv : Mv.IsNonemptyWordModel, TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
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
      ∀ (hq : 0 < qq X) (σ : Fin X.J ≃ Fin X.J) (s t : ℕ → ℕ),
        (∀ ii : Fin X.J, t ii = wordCopyStart X wj f1 N i.factorial ta cc (σ ii) ∧
          s (ii + 1) = wordCopyStart X wj f1 N i.factorial ta cc (σ ii) + (wj (σ ii)).length) →
        (∀ ii y, s ii ≤ y → y < t ii → ∀ j, ¬ (wordCopyStart X wj f1 N i.factorial ta cc j ≤ y ∧
          y < wordCopyStart X wj f1 N i.factorial ta cc j + (wj j).length)) →
        (∀ (β : Type) (G : ℕ → ℕ → List β), (∀ a b c, a ≤ b → b ≤ c → G a c = G a b ++ G b c) →
          G wep.length i.factorial = G (s 0) (t 0) ++
            (List.ofFn fun ii : Fin X.J => G (t ii) (s (ii + 1)) ++ G (s (ii + 1)) (t (ii + 1))).flatten) →
      ∀ j, ∃ (kk : SourceLatticeEndFamily Md) (kv : TargetLatticeEndFamily X Mv), ValidK Md Mv ej ejv j kk kv ∧
        ∀ (K' : Fin X.J → SourceLatticeEndFamily Md) (KV' : Fin X.J → TargetLatticeEndFamily X Mv), K' j = kk → KV' j = kv →
          (∀ j', ValidK Md Mv ej ejv j' (K' j') (KV' j')) →
          MuLe Mv ev (fun j' κ => ev j' κ * cutProd X.J
            (fun ii => WordRotation.RestrictedWordOperator₂ Mv hAv.2.1 κ (((rdN X i.factorial d s t ii).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j')))
            (fun j'' => KV' j'' j' κ) σ (exponentialPolynomialValue j' κ)) j ka (c + X.J * c0)

end WordOperatorStatements
end G
end PadicSections
