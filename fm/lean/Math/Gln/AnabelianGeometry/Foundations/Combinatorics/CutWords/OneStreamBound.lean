import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.OneStreamBlock
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.OneStreamStatement
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.RegionValuationBound
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.CutProductWord

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet TruncatedWittModel BlockPositionFacts DigitLetterLifts PositionWordConcatenation ListDefaultLookup WordOperatorAppend BlockLists

theorem liftV_mem_SB_of_inBackground {K : Type} [Field K] (X : Src K) (hq : 0 < qq X) (l : Fin 3 → ℕ) (h : InBackground (qq X) l) :
    targetLetterOfDigits X hq l ∈ BackgroundLetterSet X := by
  obtain ⟨-, h⟩ := h
  simp only [BackgroundLetterSet, Set.mem_setOf_eq, targetLetterOfDigits]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; exact ⟨Nat.zero_mod _, Nat.mod_eq_of_lt (by omega)⟩
  · right; left; rw [h1, h2]; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.zero_mod _⟩
  · right; right; rw [h1, h2]; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

theorem singleStreamValuationBound_of_model (hR : Hzk.R1c) : SingleStreamValuationBound := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 hAv h4 hTg hKJ c0 e ep ev exponentialPolynomialValue hMin c ej ejv
    hConj m ka hcm hmk hck wep wj hwep hwjne hEp hEj f1 ga0 hf1q hga0q hga0G hTF hTB n₀ hkn N i d ta
    cc hN hPat hq σ s t hts hgap hcut j
  classical
  obtain ⟨k, rfl⟩ : ∃ k, ka = k + 1 := ⟨ka - 1, by omega⟩
  obtain ⟨-, hfl, -, -⟩ := hR p K X hX om hA W0 hW0
  have hT := hAv.2.1
  obtain ⟨hn, hn0, hLn, hdq, hla, hA1, hA2, hA3, huw, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11,
    hA12⟩ := pos_facts X wep wj f1 (ga0 ++ f1) n₀ N i d ta cc hwep hTF.1 (by simp) hPat
  obtain ⟨hMe, hMep, hMee, hMev, hMrk, hMmu⟩ := hMin
  have hwq : ∀ j', ∀ l ∈ wj j', ∀ idx, l idx < qq X := hEj.1
  have hL0 : 0 < wep.length := List.length_pos_of_ne_nil hwep
  have hℓ : ∀ j', 1 ≤ (wj j').length := fun j' => List.length_pos_of_ne_nil (hwjne j')
  obtain ⟨kk, kv, hVK, hblkK⟩ := singleStream_blk hR X hX om hA Md W0 Mv hW0 hAv hTg c ej ejv hConj m k hcm hmk
    wj hwq hEj.2.2.1 (fun j' u hu κ hκ j'' x => (hEj.2.2.2.2 j' u hu κ hκ).2 j'' x) f1 ga0 hf1q hga0q
    hga0G hTF hTB N hN hq i.factorial d j (streamBlockStart X i.factorial ta j) (wordCopyStart X wj f1 N i.factorial ta cc j) (aN X i.factorial j) (hA2 j).1 (hA2 j).2
    (hA3 j) (hA5 j) (hA6 j)
  refine ⟨kk, kv, hVK, ?_⟩
  intro K' KV' hK'j hKV'j hVall
  have hKw : ∀ j', ∃ u : List (LetterTuple X), u ≠ [] ∧ (∀ a ∈ u, a ∈ Slj X j') ∧ ∀ κ ≤ k + 1,
      (∀ x : Md.L κ, (K' j' κ x : Md.A κ) = Md.ModelWordOperator κ u x) ∧
      ∀ j'' (x : Mv.L κ), (KV' j' j'' κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j'')) x :=
    fun j' => (hVall j').1 (k + 1)
  choose uk huk0 hukS hukw using hKw
  obtain ⟨U, hU⟩ : ∃ U : Fin X.J → List (SiV X), U = fun j' => (uk j').map (KummerReductionSourceData.prj X j) := ⟨_, rfl⟩
  obtain ⟨ej', hej'⟩ : ∃ f : ℕ → SiV X, f = fun y => targetLetterOfDigits X hq (DigitBackgroundSet.prj j (uL X i.factorial d y)) := ⟨_, rfl⟩
  obtain ⟨mwj, hmwj⟩ : ∃ mw : ℕ → List (SiV X),
      mw = wordAtPosition (wordCopyStart X wj f1 N i.factorial ta cc) (fun j' => (wj j').length) U ej' := ⟨_, rfl⟩
  have hdisq : ∀ j1 j2, j1 ≠ j2 → ∀ y, wordCopyStart X wj f1 N i.factorial ta cc j1 ≤ y →
      y < wordCopyStart X wj f1 N i.factorial ta cc j1 + (wj j1).length → wordCopyStart X wj f1 N i.factorial ta cc j2 ≤ y →
      y < wordCopyStart X wj f1 N i.factorial ta cc j2 + (wj j2).length → False := by
    intro j1 j2 hne y h1 h2 h3 h4
    have := hA2 j1; have := hA2 j2
    exact hA4 j1 j2 hne y (by omega) (by omega) (by omega) (by omega)
  obtain ⟨blk, hblk⟩ : ∃ b, b = blkOf X wj f1 (ga0 ++ f1) N := ⟨_, rfl⟩
  obtain ⟨bj, hbj⟩ : ∃ b, b = streamBlockStart X i.factorial ta j := ⟨_, rfl⟩
  obtain ⟨qj, hqj⟩ : ∃ b, b = wordCopyStart X wj f1 N i.factorial ta cc j := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓj⟩ : ∃ b, b = (wj j).length := ⟨_, rfl⟩
  have hbA : wep.length ≤ bj ∧ bj + blk.length ≤ i.factorial := by rw [hbj, hblk]; exact hA1 j
  have hqA : bj + f1.length ≤ qj ∧ qj + ℓ + f1.length ≤ bj + blk.length := by
    rw [hbj, hqj, hblk, hℓj]; exact hA2 j
  obtain ⟨hej, hpre, hsuf, -, -, -⟩ := blk_lists X hq wj f1 ga0 N i.factorial d j (streamBlockStart X i.factorial ta j)
    (wordCopyStart X wj f1 N i.factorial ta cc j) (aN X i.factorial j) (hA2 j).1 (hA2 j).2 (hA3 j) (hA5 j) (hA6 j)
    hwq hf1q hga0q hEj.2.2.1 hga0G
  rw [← hblk, ← hbj] at hej
  rw [← hblk] at hpre hsuf
  have hnocp_blk : ∀ y, bj ≤ y → y < bj + blk.length → ∀ j', j' ≠ j →
      ¬ (wordCopyStart X wj f1 N i.factorial ta cc j' ≤ y ∧ y < wordCopyStart X wj f1 N i.factorial ta cc j' + (wj j').length) := by
    intro y h1 h2 j' hne ⟨h3, h4⟩
    have := hA2 j'
    rw [hbj] at h1
    rw [hbj, hblk] at h2
    exact hA4 j j' (Ne.symm hne) y h1 h2 (by omega) (by omega)
  have hGmL : ConcatPositionWords mwj bj qj = f1.map (targetLetterOfDigits X hq) ++ LettersBetweenPositions (liftedBlockLetter X hq blk) f1.length (qj - bj) := by
    rw [hmwj, gm_free _ _ _ _ hℓ bj qj (fun y h1 h2 j' hin => by
      by_cases hjj : j' = j
      · rw [hjj, ← hqj] at hin; exact absurd hin.1 (by omega)
      · exact hnocp_blk y h1 (by omega) j' hjj hin)]
    rw [← hpre, ← positionWord_append _ 0 f1.length (qj - bj) (by omega) (by omega)]
    apply positionWord_congr _ _ _ _ _ _ (by omega)
    intro z hz
    rw [hej', Nat.zero_add]
    exact hej z (by omega)
  have hGmR : ConcatPositionWords mwj (qj + ℓ) (bj + blk.length) =
      LettersBetweenPositions (liftedBlockLetter X hq blk) (qj - bj + ℓ) (blk.length - f1.length) ++ f1.map (targetLetterOfDigits X hq) := by
    rw [hmwj, gm_free _ _ _ _ hℓ (qj + ℓ) (bj + blk.length) (fun y h1 h2 j' hin => by
      by_cases hjj : j' = j
      · rw [hjj, ← hqj, ← hℓj] at hin; exact absurd hin.2 (by omega)
      · exact hnocp_blk y (by omega) h2 j' hjj hin)]
    rw [← hsuf, ← positionWord_append _ (qj - bj + ℓ) (blk.length - f1.length) blk.length (by omega) (by omega)]
    apply positionWord_congr _ _ _ _ _ _ (by omega)
    intro z hz
    rw [hej', show qj + ℓ + z = bj + (qj - bj + ℓ + z) by omega]
    exact hej _ (by omega)
  have hGmC : ConcatPositionWords mwj qj (qj + ℓ) = U j := by rw [hmwj, hqj, hℓj]; exact gm_copy _ _ _ _ hℓ hdisq j
  have hBk : ConcatPositionWords mwj bj (bj + blk.length) = f1.map (targetLetterOfDigits X hq) ++ LettersBetweenPositions (liftedBlockLetter X hq blk) f1.length (qj - bj) ++
      U j ++ LettersBetweenPositions (liftedBlockLetter X hq blk) (qj - bj + ℓ) (blk.length - f1.length) ++ f1.map (targetLetterOfDigits X hq) := by
    rw [gm_split mwj bj qj _ (by omega) (by omega), gm_split mwj qj (qj + ℓ) _ (by omega) (by omega),
      hGmL, hGmC, hGmR]
    simp only [List.append_assoc]
  have hK : ∀ x : Mv.L (k + 1), (kv j (k + 1) x : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) (U j) x := by
    intro x; rw [← hKV'j, hU]; exact (hukw j (k + 1) le_rfl).2 j x
  obtain ⟨z, hz, hzw⟩ := hblkK (U j) hK
  have hBk' : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) (ConcatPositionWords mwj bj (bj + blk.length)) x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) z : PowerQuotientRing W0 (p : W0) (k + 1)) •
        Mv.ModelWordOperator (k + 1) (f1.map (targetLetterOfDigits X hq)) x := by
    intro x hx; rw [hBk, hblk, hqj, hbj, hℓj]; exact hzw x hx
  have hnocp_seg : ∀ j'', j'' ≠ j → ∀ y, rN X i.factorial j j'' ≤ y → y < rN X i.factorial j j'' + wep.length →
      ∀ j', ¬ (wordCopyStart X wj f1 N i.factorial ta cc j' ≤ y ∧ y < wordCopyStart X wj f1 N i.factorial ta cc j' + (wj j').length) := by
    intro j'' hne y h1 h2 j' ⟨h3, h4⟩
    have := hA2 j'
    by_cases hjj : j' = j
    · rw [hjj] at h3 h4 this
      rcases hA9 j j'' hne with h5 | h5 <;> omega
    · exact hA11 j j' (Ne.symm hjj) j'' y (by omega) (by omega) h1 h2
  have hdigw : ∀ j'', ∀ a ∈ wep.map (DigitBackgroundSet.prj j''), ∀ w, a w < qq X := by
    intro j'' a ha w
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 ha
    exact hEp.1 l0 hl0 _
  have hseg : ∀ j'', j'' ≠ j → (List.range wep.length).flatMap (fun x => mwj (rN X i.factorial j j'' + x)) =
      (wep.map (DigitBackgroundSet.prj j'')).map (targetLetterOfDigits X hq) := by
    intro j'' hne
    have e1 : (List.range wep.length).flatMap (fun x => mwj (rN X i.factorial j j'' + x)) =
        ConcatPositionWords mwj (rN X i.factorial j j'') (rN X i.factorial j j'' + wep.length) := by
      unfold ConcatPositionWords; rw [Nat.add_sub_cancel_left]
    rw [e1, hmwj, gm_free _ _ _ _ hℓ _ _ (fun y h1 h2 => hnocp_seg j'' hne y h1 h2)]
    rw [← positionWord_getD_eq_map (wep.map (DigitBackgroundSet.prj j'')) (fun _ => 0) (targetLetterOfDigits X hq)]
    apply positionWord_congr _ _ _ _ _ _ (by simp)
    intro x hx
    rw [hej', Nat.zero_add]
    simp only
    rw [hA5 j, hA8 j j'' x (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have hbg : ∀ y, wep.length ≤ y → y < i.factorial → ¬ (bj ≤ y ∧ y < bj + blk.length) →
      (∀ j'', j'' ≠ j → ¬ (rN X i.factorial j j'' ≤ y ∧ y < rN X i.factorial j j'' + wep.length)) →
      ∀ a ∈ mwj y, a ∈ BackgroundLetterSet X := by
    intro y h1 h2 hnb hns a ha
    rw [hmwj] at ha
    by_cases hc : ∃ j', wordCopyStart X wj f1 N i.factorial ta cc j' ≤ y ∧ y < wordCopyStart X wj f1 N i.factorial ta cc j' + (wj j').length
    · obtain ⟨j', hj1, hj2⟩ := hc
      have hjj : j' ≠ j := by
        rintro rfl
        apply hnb
        rw [hbj, hblk]
        have := hA2 j'
        omega
      rcases Nat.lt_or_ge (wordCopyStart X wj f1 N i.factorial ta cc j') y with h3 | h3
      · rw [wordAtPosition_eq_nil_of_interior _ _ _ _ hℓ hdisq j' y h3 hj2] at ha
        simp at ha
      · rw [show y = wordCopyStart X wj f1 N i.factorial ta cc j' by omega, wordAtPosition_start _ _ _ _ hℓ hdisq j', hU] at ha
        obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 ha
        exact (hukS j' d0 hd0).2 j (Ne.symm hjj)
    · push Not at hc
      rw [wordAtPosition_eq_singleton_of_outside _ _ _ _ hℓ y (fun j' h => by have := hc j' h.1; omega)] at ha
      rw [List.mem_singleton] at ha
      rw [ha, hej']
      simp only
      rw [hA5 j]
      apply liftV_mem_SB_of_inBackground
      exact hA12 j y h1 h2 (by rw [hbj, hblk] at hnb; exact hnb) hns
  have hsc : ∀ j'', j'' ≠ j → ∃ f' : List (SiV X), (∀ a ∈ f', a ∈ BackgroundLetterSet X) ∧ ∃ t : W0,
      ‖(p : PadicAlgCl p) ^ c0‖ ≤ ‖(t : PadicAlgCl p)‖ ∧ ∀ x ∈ Mv.L (k + 1),
        Mv.ModelWordOperator (k + 1) ((wep.map (DigitBackgroundSet.prj j'')).map (targetLetterOfDigits X hq)) x =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) t : PowerQuotientRing W0 (p : W0) (k + 1)) • Mv.ModelWordOperator (k + 1) f' x := by
    intro j'' _
    obtain ⟨f', hf'q, hTF', t', ht', htw'⟩ := hEp.2.1 j''
    have hrep' := hasTargetDigitLetters_map_targetLetterOfDigits X hq f' hf'q
    exact ⟨f'.map (targetLetterOfDigits X hq), (hTF'.2 _ hrep').1, t', ht',
      fun x hx => htw' _ _ (hasTargetDigitLetters_map_targetLetterOfDigits X hq _ (hdigw j'')) hrep' x hx⟩
  obtain ⟨ue, -, hueS, huew⟩ := hMe (k + 1)
  have hEjS : ∀ a ∈ ue.map (KummerReductionSourceData.prj X j), a ∈ BackgroundLetterSet X := by
    intro a ha
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 ha
    exact hueS d0 hd0 j
  have hevw : ∀ y : Mv.L (k + 1), (ev j (k + 1) y : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) (ue.map (KummerReductionSourceData.prj X j)) y :=
    (huew (k + 1) le_rfl).2 j
  have hFF1e : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ (ev j) := by
    intro κ₀
    obtain ⟨u, hu, -, hw⟩ := hMe κ₀
    exact ⟨u.map (KummerReductionSourceData.prj X j), by simpa using hu, fun _ _ => trivial, fun κ hκ x => (hw κ hκ).2 j x⟩
  obtain ⟨rh1, bv, -⟩ := CompatibleBases.s1_holds W0 (p : W0) (SiV X) Mv hAv hfl Set.univ (ev j) hFF1e
    (fun κ => (hMev j κ).1)
  have : IsLocalRing (PowerQuotientRing W0 (p : W0) 1) := (hfl 1 le_rfl).2
  obtain rfl : rh1 = 1 := by
    rw [← hMrk j, Module.finrank_eq_card_basis (bv 1), Fintype.card_fin]
  have hepv : exponentialPolynomialValue j (k + 1) * ev j (k + 1) = exponentialPolynomialValue j (k + 1) := by
    obtain ⟨h1', h2'⟩ := hMev j (k + 1)
    calc exponentialPolynomialValue j (k + 1) * ev j (k + 1) = (ev j (k + 1) * exponentialPolynomialValue j (k + 1) * ev j (k + 1)) * ev j (k + 1) := by
          rw [h2']
      _ = ev j (k + 1) * exponentialPolynomialValue j (k + 1) * (ev j (k + 1) * ev j (k + 1)) := by simp only [mul_assoc]
      _ = exponentialPolynomialValue j (k + 1) := by rw [h1', h2']
  have hepw : ∀ y : Mv.L (k + 1), (exponentialPolynomialValue j (k + 1) y : Mv.A (k + 1)) =
      Mv.ModelWordOperator (k + 1) ((wep.map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)) y :=
    (hEp.2.2 _ (hasSourceDigitLetters_map_sourceLetterOfDigits X hq wep hEp.1) (k + 1) le_rfl).2 j
  obtain ⟨fj0, hfj0q, hTFj, tj, htj, htwj⟩ := hEp.2.1 j
  have hrepj := hasTargetDigitLetters_map_targetLetterOfDigits X hq fj0 hfj0q
  have hwepV : HasTargetDigitLetters ((wep.map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)) (wep.map (DigitBackgroundSet.prj j)) := by
    have : (wep.map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j) = (wep.map (DigitBackgroundSet.prj j)).map (targetLetterOfDigits X hq) := by
      rw [List.map_map, List.map_map]; rfl
    rw [this]; exact hasTargetDigitLetters_map_targetLetterOfDigits X hq _ (hdigw j)
  have hrep1 := hasTargetDigitLetters_map_targetLetterOfDigits X hq f1 hf1q
  have hwordNeNil : f1.map (targetLetterOfDigits X hq) ≠ [] := by simpa using hTF.1
  have hKw' : ∀ j'', KV' j'' j (k + 1) = WordRotation.RestrictedWordOperator₂ Mv hT (k + 1) (U j'') := by
    intro j''
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [WordRotation.rw_apply, hU]
    exact (hukw j'' (k + 1) le_rfl).2 j x
  have hcw := CutProductWord.cutProd_word (WordRotation.RestrictedWordOperator₂ Mv hT (k + 1)) (WordRotation.rw_append Mv hT (k + 1)) X.J
    (fun ii => WordRotation.RestrictedWordOperator₂ Mv hAv.2.1 (k + 1) (((rdN X i.factorial d s t ii).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)))
    (fun j'' => KV' j'' j (k + 1)) σ
    (fun ii => ((rdN X i.factorial d s t ii).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)) U (fun ii => rfl) hKw'
  have hgapw : ∀ ii : ℕ, ConcatPositionWords mwj (s ii) (t ii) = ((rdN X i.factorial d s t ii).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j) := by
    intro ii
    rw [hmwj, gm_free _ _ _ _ hℓ _ _ (fun y h1 h2 => hgap ii y h1 h2)]
    unfold rdN LettersBetweenPositions
    rw [List.map_map, List.map_map, hej']
    rfl
  have hcopyw : ∀ ii : Fin X.J, ConcatPositionWords mwj (t ii) (s (ii + 1)) = U (σ ii) := by
    intro ii
    rw [(hts ii).1, (hts ii).2, hmwj]
    exact gm_copy _ _ _ _ hℓ hdisq (σ ii)
  have hword : ((rdN X i.factorial d s t ((0 : Fin (X.J + 1)) : ℕ)).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j) ++
      (List.ofFn fun ii : Fin X.J => U (σ ii) ++
        ((rdN X i.factorial d s t (ii.succ : ℕ)).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)).flatten =
      ConcatPositionWords mwj wep.length i.factorial := by
    have hofn : (List.ofFn fun ii : Fin X.J => U (σ ii) ++
        ((rdN X i.factorial d s t (ii.succ : ℕ)).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)) =
        List.ofFn fun ii : Fin X.J => ConcatPositionWords mwj (t ii) (s (ii + 1)) ++ ConcatPositionWords mwj (s (ii + 1)) (t (ii + 1)) :=
      congrArg List.ofFn (funext fun ii => by rw [hcopyw, Fin.val_succ, hgapw])
    rw [hcut (SiV X) (ConcatPositionWords mwj) (fun a b c => gm_split mwj a b c), Fin.val_zero, ← hgapw 0, hofn]
  have hgv : ∀ y : Mv.L (k + 1), ((ev j (k + 1) * cutProd X.J
      (fun ii => WordRotation.RestrictedWordOperator₂ Mv hAv.2.1 (k + 1) (((rdN X i.factorial d s t ii).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)))
      (fun j'' => KV' j'' j (k + 1)) σ (exponentialPolynomialValue j (k + 1))) y : Mv.A (k + 1)) =
      Mv.ModelWordOperator (k + 1) (ue.map (KummerReductionSourceData.prj X j)) (Mv.ModelWordOperator (k + 1) (ConcatPositionWords mwj wep.length i.factorial) (exponentialPolynomialValue j (k + 1) y)) := by
    intro y
    rw [CutProductWord.cutProd_eq_cutProd_one_mul, hcw, hword, Module.End.mul_apply, hevw, Module.End.mul_apply, WordRotation.rw_apply]
  obtain ⟨tt, htt, hfin⟩ := MuOfRegions.mu_of_regions hW0 Mv hAv hTg k c c0 j mwj i.factorial wep.length bj
    blk.length hbA.1 hbA.2 (rN X i.factorial j) (fun j'' => (wep.map (DigitBackgroundSet.prj j'')).map (targetLetterOfDigits X hq)) hseg
    (hA7 j) (fun j'' h => by rw [hbj, hblk]; exact hA9 j j'' h) (fun j' j'' _ _ hne => hA10 j j' j'' hne)
    hbg hsc (ev j (k + 1)) (exponentialPolynomialValue j (k + 1)) _ (hMev j (k + 1)).1 hepv (bv (k + 1)) (ue.map (KummerReductionSourceData.prj X j))
    ((wep.map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j)) (f1.map (targetLetterOfDigits X hq)) (fj0.map (targetLetterOfDigits X hq)) hEjS
    (hTFj.2 _ hrepj).1 (hTF.2 _ hrep1).1 hwordNeNil hevw hepw hgv tj z htj hz (htwj _ _ hwepV hrepj) hBk'
    (hTF.2 _ hrep1).2 ((hTFj.2 _ hrepj).2 (k + 1) (by omega) le_rfl)
  exact ⟨tt, htt, hfin⟩

end WordOperatorStatements
end G
end PadicSections
