import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.OneStreamStatement
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.CutPositionsOrdered
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.CutProductFamily
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.CutProductWord
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.WittMatrices

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet BlockPositionFacts DigitLetterLifts TruncatedWittModel

theorem patternValuationBound_of_singleStream (hS : SingleStreamValuationBound) : PatternValuationBound := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK c0 e ep ev exponentialPolynomialValue hMD c ej ejv hCD
    m ka hcm hmk hck wep wj hwep hwj hW1 hW2 f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta cc hN hpat
  have hq : 0 < qq X := lt_trans (by norm_num) (WittIntegralReciprocalRoots.q_gt_two p X hX)
  have hf1 : f1 ≠ [] := t4.1
  obtain ⟨hn, -, hLn, -, -, hA1, hA2, hcopy, hwepx, hbdis, -⟩ :=
    pos_facts X wep wj f1 (ga0 ++ f1) n₀ N i d ta cc hwep hf1 (by simp) hpat
  obtain ⟨σ, s, t, hs0, htJ, hct, hst, hts, hfree, htele⟩ :=
    TelescopingCutRefined.exists_ordered_cut_positions X.J wep.length i.factorial (wordCopyStart X wj f1 N i.factorial ta cc) (fun j => (wj j).length)
      (fun j => List.length_pos_of_ne_nil (hwj j)) (fun j => by have := (hA1 j).1; have := (hA2 j).1; omega)
      (fun j => by have := (hA1 j).2; have := (hA2 j).2; omega) hLn
      (fun j j' hjj y h1y h2y h3y h4y => hbdis j j' hjj y
        (by have := (hA2 j).1; omega) (by have := (hA2 j).2; omega)
        (by have := (hA2 j').1; omega) (by have := (hA2 j').2; omega))
  have hS' := hS p K X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK c0 e ep ev exponentialPolynomialValue hMD c ej ejv hCD
    m ka hcm hmk hck wep wj hwep hwj hW1 hW2 f1 ga0 t1 t2 t3 t4 t5 n₀ hn₀ N i d ta cc hN hpat
    hq σ s t hct hfree htele
  choose kk kv hV hM using hS'
  let rd : Fin (X.J + 1) → List (Idx X.J X.t → ℕ) := fun ii => rdN X i.factorial d s t ii
  have hrdq : ∀ ii, ∀ a ∈ rd ii, ∀ idx, a idx < qq X := by
    intro ii a ha idx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha
    exact Nat.mod_lt _ hq
  let Q : Fin (X.J + 1) → SourceLatticeEndFamily Md := fun ii κ => WordRotation.RestrictedWordOperator₂ Md h1.2.1 κ ((rd ii).map (sourceLetterOfDigits X hq))
  let Qv : Fin (X.J + 1) → TargetLatticeEndFamily X Mv := fun ii j κ =>
    WordRotation.RestrictedWordOperator₂ Mv h2.2.1 κ (((rd ii).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j))
  have hep : ∀ κ, e κ * ep κ = ep κ := fun κ =>
    (PeriodicCornerMatrix.src_id (e κ) (ep κ) (hMD.2.2.1 κ).1 (hMD.2.2.1 κ).2).1
  have hepv : ∀ j κ, ev j κ * exponentialPolynomialValue j κ = exponentialPolynomialValue j κ := fun j κ =>
    (PeriodicCornerMatrix.src_id (ev j κ) (exponentialPolynomialValue j κ) (hMD.2.2.2.1 j κ).1 (hMD.2.2.2.1 j κ).2).1
  refine ⟨kk, kv, fun κ => e κ * cutProd X.J (fun ii => Q ii κ) (fun j => kk j κ) σ (ep κ),
    fun κ => cutProd X.J (fun ii => Q ii κ) (fun j => kk j κ) σ 1 * e κ,
    fun j' κ => ev j' κ * cutProd X.J (fun ii => Qv ii j' κ) (fun j'' => kv j'' j' κ) σ (exponentialPolynomialValue j' κ),
    fun j κ => cutProd X.J (fun ii => Qv ii j κ) (fun j' => kv j' j κ) σ 1 * ev j κ,
    ⟨σ, rd, Q, Qv, ?_, ?_, hV, fun κ => rfl, fun j κ => rfl⟩, ?_, fun κ => ?_, fun j κ => ?_,
    fun j => hM j kk kv rfl rfl hV⟩
  ·
    have hG : ∀ a b c', a ≤ b → b ≤ c' → PositionWordConcatenation.LettersBetweenPositions (uL X i.factorial d) a c' =
        PositionWordConcatenation.LettersBetweenPositions (uL X i.factorial d) a b ++ PositionWordConcatenation.LettersBetweenPositions (uL X i.factorial d) b c' :=
      fun a b c' hab hbc => PositionWordConcatenation.positionWord_append _ a b c' hab hbc
    have hu : uW X i.factorial d = PositionWordConcatenation.LettersBetweenPositions (uL X i.factorial d) 0 i.factorial := by
      simp [uW, PositionWordConcatenation.LettersBetweenPositions]
    have hw0 : PositionWordConcatenation.LettersBetweenPositions (uL X i.factorial d) 0 wep.length = wep := by
      apply List.ext_get
      · simp [PositionWordConcatenation.LettersBetweenPositions]
      · intro x h1' h2'
        simp only [PositionWordConcatenation.LettersBetweenPositions, List.get_eq_getElem, List.getElem_map, List.getElem_range, Nat.zero_add]
        exact hwepx x h2'
    have hcp : ∀ ii : Fin X.J, PositionWordConcatenation.LettersBetweenPositions (uL X i.factorial d) (t ii) (s (ii + 1)) = wj (σ ii) := by
      intro ii
      rw [(hct ii).1, (hct ii).2]
      apply List.ext_get
      · simp [PositionWordConcatenation.LettersBetweenPositions]
      · intro x h1' h2'
        simp only [PositionWordConcatenation.LettersBetweenPositions, List.get_eq_getElem, List.getElem_map, List.getElem_range]
        exact hcopy (σ ii) x h2'
    rw [hu, hG 0 wep.length i.factorial (Nat.zero_le _) hLn, hw0, htele _ _ hG]
    simp only [rd, rdN, hcp, Fin.val_zero, Fin.val_succ, List.append_assoc]
  · intro ii u hu κ _
    have hue := eq_map_sourceLetterOfDigits X hq (rd ii) (hrdq ii) u hu
    subst hue
    exact ⟨fun x => rfl, fun j x => rfl⟩
  · exact WordFamilyCut.cutProduct_family_relation Md Mv h1 h2 e ev hMD.1 σ (fun ii => (rd ii).map (sourceLetterOfDigits X hq)) Q Qv
      (fun ii κ x => rfl) (fun ii j κ x => rfl) kk kv (fun j => (hV j).1)
  · beta_reduce
    rw [CutProductWord.cutProd_eq_cutProd_one_mul]
    simp only [mul_assoc, hep]
  · beta_reduce
    rw [CutProductWord.cutProd_eq_cutProd_one_mul]
    simp only [mul_assoc, hepv]

end WordOperatorStatements
end G
end PadicSections
