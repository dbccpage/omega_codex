import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.LatticeEndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.BlockLetters
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.BlockScalar
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.LevelReduction
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.CompatibleBases

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet TruncatedWittModel BlockPositionFacts DigitLetterLifts PositionWordConcatenation ListDefaultLookup WordOperatorAppend BlockLists

theorem singleStream_blk (hR : Hzk.R1c) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (hX : SrcAx p X)
    (om : TeichmullerMapData X.k p) (hA : IsAdditiveModMaximalIdeal om) (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X))
    (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (hW0 : WRing X om W0)
    (hAv : Mv.IsNonemptyWordModel) (hTg : TgtV Mv) (c : ℕ) (ej : Fin X.J → SourceLatticeEndFamily Md) (ejv : Fin X.J → TargetLatticeEndFamily X Mv)
    (hConj : ConjData Md Mv c ej ejv) (m k : ℕ) (hcm : c < m) (hmk : m < k + 1)
    (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (hwq : ∀ j', ∀ l ∈ wj j', ∀ idx, l idx < qq X)
    (hwG : ∀ j', DigitWordLettersInG X ((wj j').map (DigitBackgroundSet.prj j')))
    (hejw : ∀ j' (u : List (LetterTuple X)), HasSourceDigitLetters u (wj j') → ∀ κ ≤ k + 1, ∀ j'' (x : Mv.L κ),
      (ejv j' j'' κ x : Mv.A κ) = Mv.ModelWordOperator κ (u.map (KummerReductionSourceData.prj X j'')) x)
    (f1 ga0 : List (Fin 3 → ℕ)) (hf1q : ∀ l ∈ f1, ∀ w, l w < qq X) (hga0q : ∀ l ∈ ga0, ∀ w, l w < qq X)
    (hga0G : DigitWordLettersInG X ga0) (hTF : IsRankOneIdempotentWord Mv (k + 1) f1)
    (hTB : TgtBlk Mv (k + 1) m f1 (ga0 ++ f1) (fun j => (wj j).map (DigitBackgroundSet.prj j)))
    (N : ℕ) (hN : 1 ≤ N) (hq : 0 < qq X) (nn : ℕ) (d : ℕ → Fin 3 → ℕ) (j : Fin X.J) (bj qj a : ℕ)
    (h1 : bj + f1.length ≤ qj)
    (h2 : qj + (wj j).length + f1.length ≤ bj + (blkOf X wj f1 (ga0 ++ f1) N).length)
    (hA3 : ∀ x (hx : x < (wj j).length), uL X nn d (qj + x) = (wj j).get ⟨x, hx⟩)
    (hA5 : ∀ y, DigitBackgroundSet.prj j (uL X nn d y) = d ((a + y) % nn))
    (hA6 : ∀ x (hx : x < (blkOf X wj f1 (ga0 ++ f1) N).length),
      d ((a + (bj + x)) % nn) = (blkOf X wj f1 (ga0 ++ f1) N).get ⟨x, hx⟩) :
    ∃ (kk : SourceLatticeEndFamily Md) (kv : TargetLatticeEndFamily X Mv), ValidK Md Mv ej ejv j kk kv ∧ ∀ uK : List (SiV X),
      (∀ x : Mv.L (k + 1), (kv j (k + 1) x : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) uK x) →
      ∃ z : W0, ‖(p : PadicAlgCl p) ^ c‖ ≤ ‖(z : PadicAlgCl p)‖ ∧ ∀ x ∈ Mv.L (k + 1),
        Mv.ModelWordOperator (k + 1) (f1.map (targetLetterOfDigits X hq) ++ LettersBetweenPositions (liftedBlockLetter X hq (blkOf X wj f1 (ga0 ++ f1) N)) f1.length (qj - bj) ++
          uK ++ LettersBetweenPositions (liftedBlockLetter X hq (blkOf X wj f1 (ga0 ++ f1) N)) (qj - bj + (wj j).length)
            ((blkOf X wj f1 (ga0 ++ f1) N).length - f1.length) ++ f1.map (targetLetterOfDigits X hq)) x =
        (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) z : PowerQuotientRing W0 (p : W0) (k + 1)) •
          Mv.ModelWordOperator (k + 1) (f1.map (targetLetterOfDigits X hq)) x := by
  classical
  obtain ⟨-, hfl, hnd, -⟩ := hR p K X hX om hA W0 hW0
  have hunit : ∀ (κ : ℕ) (w : W0),
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ 1}) w : PowerQuotientRing W0 (p : W0) 1) ≠ 0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) w : PowerQuotientRing W0 (p : W0) κ) := by
    intro κ w hw
    rcases hW0.2.2.2 w with hu | hd
    · exact hu.map _
    · exact absurd (Ideal.Quotient.eq_zero_iff_mem.2
        (by rw [pow_one]; exact Ideal.mem_span_singleton.2 hd)) hw
  have : IsLocalRing (PowerQuotientRing W0 (p : W0) (k + 1)) := (hfl (k + 1) (by omega)).2
  obtain ⟨hCF, -, hCIv, hCrk2, -, hCcl⟩ := hConj j
  obtain ⟨⟨Lr, -, -, hLrs, hLrb, hSnz, -, ⟨uG, huG, -, huGLr⟩⟩, -⟩ := hTg
  obtain ⟨hej, hpre, hsuf, hE', hGl, hdig⟩ := blk_lists X hq wj f1 ga0 N nn d j bj qj a h1 h2 hA3 hA5
    hA6 hwq hf1q hga0q hwG hga0G
  set blk := blkOf X wj f1 (ga0 ++ f1) N with hblk
  set ℓ := (wj j).length with hℓ
  obtain ⟨uF, huF⟩ : ∃ u : List (SiV X), u = f1.map (targetLetterOfDigits X hq) := ⟨_, rfl⟩
  obtain ⟨uX, huX⟩ : ∃ u : List (SiV X), u = LettersBetweenPositions (liftedBlockLetter X hq blk) f1.length (qj - bj) := ⟨_, rfl⟩
  obtain ⟨uE, huE⟩ : ∃ u : List (SiV X), u = LettersBetweenPositions (liftedBlockLetter X hq blk) (qj - bj) (qj - bj + ℓ) := ⟨_, rfl⟩
  obtain ⟨uY, huY⟩ : ∃ u : List (SiV X), u = LettersBetweenPositions (liftedBlockLetter X hq blk) (qj - bj + ℓ) (blk.length - f1.length) :=
    ⟨_, rfl⟩
  rw [← huF, ← huX, ← huY]
  have hLrT : ∀ u : List (SiV X), ∀ z ∈ Lr, Mv.ModelWordOperator 1 u z ∈ Lr := by
    intro u; induction u with
    | nil => intro z hz; simpa [tw_nil] using hz
    | cons d u ih => intro z hz; rw [tw_cons, Module.End.mul_apply]; exact ih _ (hLrs d z hz)
  have hbij : ∀ u : List (SiV X), (∀ a ∈ u, a ∈ GapLetters X) →
      Set.BijOn (Mv.ModelWordOperator 1 u) (Lr : Set (Mv.A 1)) Lr := by
    intro u; induction u with
    | nil =>
      intro _
      rw [tw_nil]
      exact ⟨fun x hx => by simpa using hx, fun x _ y _ h => by simpa using h, fun x hx => ⟨x, hx, by simp⟩⟩
    | cons d u ih =>
      intro hu
      rw [tw_cons]
      exact (ih (fun a ha => hu a (List.mem_cons_of_mem _ ha))).comp (hLrb d (hu d (by simp)))
  have hlift : ∀ z ∈ Lr, ∃ x ∈ Mv.L (k + 1), down Mv k x = z := by
    intro z hz
    have hz' : z ∈ TruncatedWittModel.StabOn (Mv.ModelWordOperator 1 uG) (Mv.L 1) := by rw [huGLr]; exact hz
    obtain ⟨x, hx, hxz⟩ := PsiStableImage.psi_surj Mv uG (fun κ => (hAv.2.2.2.2.2 κ uG huG).2.1) k hz'
    obtain ⟨y, hyL, hyx⟩ := PsiStableImage.stab_img _ _ x hx
    refine ⟨x, ?_, by rw [← psi_down]; exact hxz⟩
    rw [← hyx]; exact tw_mem Mv hAv _ uG y hyL
  have hFF1 : IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ (ejv j j) := by
    intro κ₀
    obtain ⟨u, hu, -, hw⟩ := hCF κ₀
    exact ⟨u.map (KummerReductionSourceData.prj X j), by simpa using hu, fun _ _ => trivial, fun κ hκ x => (hw κ hκ).2 j x⟩
  obtain ⟨rh, bE, -⟩ := CompatibleBases.s1_holds W0 (p : W0) (SiV X) Mv hAv hfl Set.univ (ejv j j) hFF1 (hCIv j)
  have : IsLocalRing (PowerQuotientRing W0 (p : W0) 1) := (hfl 1 le_rfl).2
  obtain rfl : rh = 2 := by
    rw [← hCrk2, Module.finrank_eq_card_basis (bE 1), Fintype.card_fin]
  have hEw : ∀ x : Mv.L (k + 1), (ejv j j (k + 1) x : Mv.A (k + 1)) = Mv.ModelWordOperator (k + 1) uE x := by
    intro x
    rw [huE, hE']
    exact hejw j _ (hasSourceDigitLetters_map_sourceLetterOfDigits X hq _ (hwq j)) (k + 1) le_rfl j x
  have hGw : ∀ a b, f1.length ≤ a → b ≤ blk.length - f1.length → ∀ x ∈ LettersBetweenPositions (liftedBlockLetter X hq blk) a b, x ∈ GapLetters X := by
    intro a b ha hb x hx
    unfold LettersBetweenPositions at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hz
    exact hGl _ (by omega) (by omega)
  have hrep1 : HasTargetDigitLetters uF f1 := by rw [huF]; exact hasTargetDigitLetters_map_targetLetterOfDigits X hq f1 hf1q
  obtain ⟨hf1S, hF1⟩ := hTF.2 uF hrep1
  obtain ⟨v, hv, φ, hφ, hFv⟩ := hF1 (k + 1) (by omega) le_rfl
  have huFne : uF ≠ [] := by rw [huF]; simpa using hTF.1
  have hy := hSnz uF huFne hf1S
  obtain ⟨t0, ht0, hbl⟩ := hTB
  have hbl' := hbl N hN (blk.map (targetLetterOfDigits X hq)) uF (hasTargetDigitLetters_map_targetLetterOfDigits X hq blk hdig) hrep1
  have hsplit : blk.map (targetLetterOfDigits X hq) = uF ++ uX ++ uE ++ uY ++ uF := by
    rw [← positionWord_getD_eq_map blk (fun _ => 0) (targetLetterOfDigits X hq)]
    change LettersBetweenPositions (liftedBlockLetter X hq blk) 0 blk.length = _
    rw [positionWord_append _ 0 f1.length _ (by omega) (by omega), hpre,
      positionWord_append _ f1.length (qj - bj) _ (by omega) (by omega),
      positionWord_append _ (qj - bj) (qj - bj + ℓ) _ (by omega) (by omega),
      positionWord_append _ (qj - bj + ℓ) (blk.length - f1.length) _ (by omega) (by omega), hsuf,
      ← huF, ← huX, ← huE, ← huY]
    simp only [List.append_assoc]
  have hblk' : ∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) (uF ++ uX ++ uE ++ uY ++ uF) x =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) t0 : PowerQuotientRing W0 (p : W0) (k + 1)) •
        Mv.ModelWordOperator (k + 1) uF x := by
    intro x hx; rw [← hsplit]; exact hbl' x hx
  have htπ : ∃ α, (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) t0 : PowerQuotientRing W0 (p : W0) (k + 1)) =
      Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) ((p : W0) ^ c) * α := by
    obtain ⟨β, hβ⟩ := (hnd m t0).1 ht0.le
    refine ⟨Ideal.Quotient.mk _ ((p : W0) ^ (m - c) * β), ?_⟩
    rw [hβ, ← map_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hcm.le]
  have hXG := hGw f1.length (qj - bj) le_rfl (by omega)
  have hEG := hGw (qj - bj) (qj - bj + ℓ) (by omega) (by omega)
  have hYG := hGw (qj - bj + ℓ) (blk.length - f1.length) (by omega) le_rfl
  rw [← huX] at hXG
  rw [← huE] at hEG
  rw [← huY] at hYG
  obtain ⟨v', hEv', hprim, hKcl⟩ := BlockMu.blk_mu Mv hAv k hunit Lr v hv φ hφ uF uX uE uY hFv
    (ejv j j (k + 1)) (hCIv j (k + 1)) (bE (k + 1)) hEw (hLrT uF) (hbij uX hXG) (hbij uE hEG)
    (hbij uY hYG) hy hlift _ hblk' _ htπ
  obtain ⟨kk, kv, hVK, hnd2⟩ := hCcl (k + 1) (by omega) v' hEv' hprim
  refine ⟨kk, kv, hVK, fun uK hK => ?_⟩
  obtain ⟨z0, hz0, hzw⟩ := hKcl (kv j (k + 1)) uK hK (hVK.2.2.1 j (k + 1)) hnd2
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z0
  refine ⟨z, ?_, hzw⟩
  by_contra h
  push Not at h
  obtain ⟨β, hβ⟩ := (hnd c z).1 h.le
  exact hz0 ⟨Ideal.Quotient.mk _ β, by rw [hβ, map_mul]⟩

end WordOperatorStatements
end G
end PadicSections
