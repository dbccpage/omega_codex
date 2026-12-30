import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.LatticeEndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.CutProductWord
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TraceSwap

noncomputable section

namespace PadicSections
namespace G
namespace WordFamilyCut

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel

theorem cutProduct_family_relation {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
    {W0 : Subring (PadicAlgCl p)}
    (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X))
    (hAd : Md.IsNonemptyWordModel) (hAv : Mv.IsNonemptyWordModel)
    (e : SourceLatticeEndFamily Md) (ev : TargetLatticeEndFamily X Mv) (he : FFm Md Mv (LettersWithAllStreamsIn X) e ev)
    (σ : Fin X.J ≃ Fin X.J) (rw : Fin (X.J + 1) → List (LetterTuple X)) (Q : Fin (X.J + 1) → SourceLatticeEndFamily Md)
    (Qv : Fin (X.J + 1) → TargetLatticeEndFamily X Mv)
    (hQ : ∀ i κ (x : Md.L κ), (Q i κ x : Md.A κ) = Md.ModelWordOperator κ (rw i) x)
    (hQv : ∀ i j κ (x : Mv.L κ), (Qv i j κ x : Mv.A κ) = Mv.ModelWordOperator κ ((rw i).map (KummerReductionSourceData.prj X j)) x)
    (kk : Fin X.J → SourceLatticeEndFamily Md) (kv : Fin X.J → TargetLatticeEndFamily X Mv)
    (hk : ∀ j, FFm Md Mv (Slj X j) (kk j) (kv j)) :
    FFm Md Mv Set.univ (fun κ => cutProd X.J (fun i => Q i κ) (fun j => kk j κ) σ 1 * e κ)
      (fun j κ => cutProd X.J (fun i => Qv i j κ) (fun j' => kv j' j κ) σ 1 * ev j κ) := by
  intro κ₀
  obtain ⟨ue, hue, -, hwe⟩ := he κ₀
  choose uk _huk _hSk hwk using fun j => hk j κ₀
  refine ⟨ue ++ (rw 0 ++ (List.ofFn fun i => uk (σ i) ++ rw i.succ).flatten), by simp [hue],
    fun _ _ => trivial, fun κ hκ => ⟨fun x => ?_, fun j x => ?_⟩⟩
  · have hR : ∀ a b : List (LetterTuple X), CutProductTraceSwap.restrictedWordOperator Md hAd κ (a ++ b) =
        CutProductTraceSwap.restrictedWordOperator Md hAd κ b * CutProductTraceSwap.restrictedWordOperator Md hAd κ a := CutProductTraceSwap.restrictedWordOperator_append Md hAd κ
    have hc := CutProductWord.cutProd_word (CutProductTraceSwap.restrictedWordOperator Md hAd κ) hR X.J (fun i => Q i κ) (fun j => kk j κ) σ rw uk
      (fun i => (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Md hAd κ (rw i) (Q i κ) (hQ i κ)).symm)
      (fun j => (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Md hAd κ (uk j) (kk j κ) (hwk j κ hκ).1).symm)
    have he' : e κ = CutProductTraceSwap.restrictedWordOperator Md hAd κ ue :=
      (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Md hAd κ ue (e κ) (hwe κ hκ).1).symm
    show ((cutProd X.J (fun i => Q i κ) (fun j => kk j κ) σ 1 * e κ) x : Md.A κ) = _
    rw [hc, he', ← hR]; rfl
  · let R : List (LetterTuple X) → Module.End (PowerQuotientRing W0 (p : W0) κ) (Mv.L κ) :=
      fun u => CutProductTraceSwap.restrictedWordOperator Mv hAv κ (u.map (KummerReductionSourceData.prj X j))
    have hR : ∀ a b : List (LetterTuple X), R (a ++ b) = R b * R a := by
      intro a b
      show CutProductTraceSwap.restrictedWordOperator Mv hAv κ ((a ++ b).map (KummerReductionSourceData.prj X j)) = _
      rw [List.map_append, CutProductTraceSwap.restrictedWordOperator_append]
    have hc := CutProductWord.cutProd_word R hR X.J (fun i => Qv i j κ) (fun j' => kv j' j κ) σ rw uk
      (fun i => (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Mv hAv κ _ (Qv i j κ) (hQv i j κ)).symm)
      (fun j' => (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Mv hAv κ _ (kv j' j κ) ((hwk j' κ hκ).2 j)).symm)
    have he' : ev j κ = R ue := (CutProductTraceSwap.restrictedWordOperator_eq_of_coe Mv hAv κ _ (ev j κ) ((hwe κ hκ).2 j)).symm
    show ((cutProd X.J (fun i => Qv i j κ) (fun j' => kv j' j κ) σ 1 * ev j κ) x : Mv.A κ) = _
    rw [hc, he', ← hR]; rfl

end WordFamilyCut
end G
end PadicSections
