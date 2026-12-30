import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFlatCompare
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFrozenFlat
import Gln.AlgebraicGeometry.Resolution.ForMathlib.BinaryCoprodBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartTowers
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

namespace ChartSetup

theorem frozenInto_frozenTotalInl_frozenUp (S : ChartSetup k Y pY) (s a b : ℕ)
    (hsa : s < a) (hab : a + 1 ≤ b) :
    S.frozenInto s a hsa ≫ S.frozenTotalInl a ≫ S.frozenUp hab =
      S.frozenInto s b (lt_of_lt_of_le hsa (le_trans (Nat.le_succ a) hab)) := by
  rw [← Category.assoc, ← S.frozenInto_succ_of_lt s a hsa, S.frozenInto_frozenUp]

theorem frozenTotalInr_frozenUp (S : ChartSetup k Y pY) (a b : ℕ) (hab : a + 1 ≤ b) :
    S.frozenTotalInr a ≫ S.frozenUp hab =
      S.frozenInto a b (lt_of_lt_of_le (Nat.lt_succ_self a) hab) := by
  rw [← S.frozenInto_self a, S.frozenInto_frozenUp]

def frozenStruct (S : ChartSetup k Y pY) (h : S.IsExtractionBlowup) (i : ℕ) :
    S.frozenTotal i ⟶ Y :=
  (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) ≫ (S.rawSeq h).structMap i

theorem frozenStruct_frozenInto (S : ChartSetup k Y pY) (h : S.IsExtractionBlowup) (s i : ℕ)
    (hs : s < i) :
    S.frozenInto s i hs ≫ S.frozenStruct h i = S.frozenι s ≫ S.resolutionDef19 s :=
  chartFrozenInto_inr_structMap S h s i hs

theorem coprodDesc_frozenStruct (S : ChartSetup k Y pY) (h : S.IsExtractionBlowup) (i : ℕ) :
    coprod.desc (S.resolutionDef19 i) (S.frozenStruct h i) = (S.rawSeq h).structMap i := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (chartRawSeq_inl_structMap S h i).symm
  · rw [coprod.inr_desc]
    rfl

end ChartSetup

namespace ChartBaseChange

variable {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']
  {S : ChartSetup k Y pY} {S' : ChartSetup k' Y' pY'}

theorem flat_baseMap (F : ChartBaseChange S S') : AlgebraicGeometry.Flat F.baseMap := by
  have hg : AlgebraicGeometry.Flat F.ambientMap := F.flat_ambientMap
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback F.isPullback_emb.flip hg

theorem reindex_succ_le (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len) :
    F.reindex j + 1 ≤ F.reindex (j + 1) :=
  F.reindex_lt_succ j hj

theorem reindex_lt_reindex (F : ChartBaseChange S S') {s j : ℕ} (hsj : s < j)
    (hj : j ≤ S'.len) : F.reindex s < F.reindex j :=
  F.reindex_lt_of_lt hsj hj

private theorem reindex_le_succ (F : ChartBaseChange S S') (j : ℕ) (hj : j + 1 ≤ S'.len) :
    F.reindex j ≤ F.reindex (j + 1) :=
  (F.reindex_lt_succ j (by omega)).le

private theorem reindex_lt_succ_of_le (F : ChartBaseChange S S') (j : ℕ) (hj : j + 1 ≤ S'.len) :
    F.reindex j < F.reindex (j + 1) :=
  F.reindex_lt_succ j (by omega)

theorem aliveCompare_aliveStruct (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    F.descentDef3 j hj ≫ S.resolutionDef19 (F.reindex j) = S'.resolutionDef19 j ≫ F.baseMap := by
  have : CategoryTheory.Mono S.emb := inferInstance
  have key : (F.descentDef3 j hj ≫ S.resolutionDef19 (F.reindex j)) ≫ S.emb
      = (S'.resolutionDef19 j ≫ F.baseMap) ≫ S.emb := by
    calc (F.descentDef3 j hj ≫ S.resolutionDef19 (F.reindex j)) ≫ S.emb
        = F.descentDef3 j hj ≫ (S.resolutionDef19 (F.reindex j) ≫ S.emb) := Category.assoc _ _ _
      _ = F.descentDef3 j hj ≫
            (S.resolutionDef21 (F.reindex j) ≫ S.ambientSeq.structMap (F.reindex j)) := by
            rw [S.aliveStruct_emb (F.reindex j)]
      _ = (F.descentDef3 j hj ≫ S.resolutionDef21 (F.reindex j)) ≫
            S.ambientSeq.structMap (F.reindex j) := (Category.assoc _ _ _).symm
      _ = (S'.resolutionDef21 j ≫ F.levelMap j hj) ≫ S.ambientSeq.structMap (F.reindex j) := by
            rw [F.aliveCompare_comp j hj]
      _ = S'.resolutionDef21 j ≫ (F.levelMap j hj ≫ S.ambientSeq.structMap (F.reindex j)) :=
            Category.assoc _ _ _
      _ = S'.resolutionDef21 j ≫ (S'.ambientSeq.structMap j ≫ F.ambientMap) := by
            rw [(F.isPullback_level j hj).w]
      _ = (S'.resolutionDef21 j ≫ S'.ambientSeq.structMap j) ≫ F.ambientMap :=
            (Category.assoc _ _ _).symm
      _ = (S'.resolutionDef19 j ≫ S'.emb) ≫ F.ambientMap := by rw [S'.aliveStruct_emb j]
      _ = S'.resolutionDef19 j ≫ (S'.emb ≫ F.ambientMap) := Category.assoc _ _ _
      _ = S'.resolutionDef19 j ≫ (F.baseMap ≫ S.emb) := by rw [F.isPullback_emb.w]
      _ = (S'.resolutionDef19 j ≫ F.baseMap) ≫ S.emb := (Category.assoc _ _ _).symm
  exact (cancel_mono S.emb).mp key

theorem isPullback_aliveStruct (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    IsPullback (F.descentDef3 j hj) (S'.resolutionDef19 j) (S.resolutionDef19 (F.reindex j))
      F.baseMap := by
  have h1 := (F.isPullback_aliveCompare j hj).paste_vert (F.isPullback_level j hj)
  have h2 : IsPullback (F.descentDef3 j hj) (S'.resolutionDef19 j ≫ S'.emb)
      (S.resolutionDef19 (F.reindex j) ≫ S.emb) F.ambientMap := by
    rw [S'.aliveStruct_emb j, S.aliveStruct_emb (F.reindex j)]
    exact h1
  exact h2.of_bot (F.aliveCompare_aliveStruct j hj) F.isPullback_emb

theorem isEmpty_of_frozen_skipped_base (F : ChartBaseChange S S') (s : ℕ) (hs : s < S.len)
    (hskip : ∀ j, j < S'.len → F.reindex j ≠ s) (Q : Scheme.{u}) (q : Q ⟶ S.frozenScheme s)
    (p : Q ⟶ Y') (hcomm : q ≫ S.frozenι s ≫ S.resolutionDef19 s = p ≫ F.baseMap) :
    IsEmpty ↥Q := by
  refine F.isEmpty_of_frozen_skipped s hs hskip Q q (p ≫ S'.emb) ?_
  calc q ≫ S.frozenι s ≫ S.resolutionDef21 s ≫ S.ambientSeq.structMap s
      = q ≫ S.frozenι s ≫ S.resolutionDef19 s ≫ S.emb := by rw [S.aliveStruct_emb s]
    _ = (q ≫ S.frozenι s ≫ S.resolutionDef19 s) ≫ S.emb := by simp only [Category.assoc]
    _ = (p ≫ F.baseMap) ≫ S.emb := by rw [hcomm]
    _ = p ≫ (F.baseMap ≫ S.emb) := Category.assoc _ _ _
    _ = p ≫ (S'.emb ≫ F.ambientMap) := by rw [F.isPullback_emb.w]
    _ = (p ≫ S'.emb) ≫ F.ambientMap := (Category.assoc _ _ _).symm

private theorem isEmpty_of_hom_to_initial {P : Scheme.{u}}
    (f : P ⟶ ⊥_ Scheme.{u}) : IsEmpty ↥P :=
  Function.isEmpty f.base

private theorem frozenStruct_succ_eq_desc (T : ChartSetup k Y pY)
    (hT : T.IsExtractionBlowup) (i : ℕ) :
    T.frozenStruct hT (i + 1) =
      coprod.desc (T.frozenStruct hT i) (T.frozenι i ≫ T.resolutionDef19 i) := by
  have hl : T.frozenTotalInl i ≫ T.frozenStruct hT (i + 1) = T.frozenStruct hT i := by
    refine T.frozenTotal_hom_ext i ?_
    intro s hs
    calc T.frozenInto s i hs ≫ T.frozenTotalInl i ≫ T.frozenStruct hT (i + 1)
        = (T.frozenInto s i hs ≫ T.frozenTotalInl i) ≫ T.frozenStruct hT (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = T.frozenInto s (i + 1) (Nat.lt_succ_of_lt hs) ≫ T.frozenStruct hT (i + 1) := by
          rw [T.frozenInto_succ_of_lt s i hs]
      _ = T.frozenι s ≫ T.resolutionDef19 s :=
          T.frozenStruct_frozenInto hT s (i + 1) (Nat.lt_succ_of_lt hs)
      _ = T.frozenInto s i hs ≫ T.frozenStruct hT i :=
          (T.frozenStruct_frozenInto hT s i hs).symm
  have hr : T.frozenTotalInr i ≫ T.frozenStruct hT (i + 1) = T.frozenι i ≫ T.resolutionDef19 i := by
    calc T.frozenTotalInr i ≫ T.frozenStruct hT (i + 1)
        = T.frozenInto i (i + 1) (Nat.lt_succ_self i) ≫ T.frozenStruct hT (i + 1) := by
          rw [T.frozenInto_self i]
      _ = T.frozenι i ≫ T.resolutionDef19 i :=
          T.frozenStruct_frozenInto hT i (i + 1) (Nat.lt_succ_self i)
  refine T.frozenTotal_succ_hom_ext i ?_ ?_
  · exact hl.trans (coprod.inl_desc _ _).symm
  · exact hr.trans (coprod.inr_desc _ _).symm

private theorem isEmpty_frozenTotal_of_skipped (F : ChartBaseChange S S')
    (h : S.IsExtractionBlowup) :
    ∀ (i : ℕ), (∀ s, s < i → s < S.len) →
      (∀ s, s < i → ∀ j, j < S'.len → F.reindex j ≠ s) →
      ∀ (P : Scheme.{u}) (q : P ⟶ S.frozenTotal i) (p : P ⟶ Y'),
        q ≫ S.frozenStruct h i = p ≫ F.baseMap → IsEmpty ↥P := by
  intro i
  induction i with
  | zero =>
      intro _ _ P q _ _
      exact isEmpty_of_hom_to_initial q
  | succ n ih =>
      intro hlt hskip P q p hcomm
      have h1 : IsPullback (initial.to (S.frozenTotal n)) (initial.to Y')
          (S.frozenStruct h n) F.baseMap :=
        isPullback_initial_of_isEmpty (S.frozenStruct h n) F.baseMap
          (fun Q a b hab =>
            ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
              (fun s hs => hskip s (Nat.lt_succ_of_lt hs)) Q a b hab)
      have h2 : IsPullback (initial.to (S.frozenScheme n)) (initial.to Y')
          (S.frozenι n ≫ S.resolutionDef19 n) F.baseMap :=
        isPullback_initial_of_isEmpty (S.frozenι n ≫ S.resolutionDef19 n) F.baseMap
          (fun Q c d hcd =>
            F.isEmpty_of_frozen_skipped_base n (hlt n (Nat.lt_succ_self n))
              (hskip n (Nat.lt_succ_self n)) Q c d hcd)
      have h3 := isPullback_coprodMap_coprodDesc (initial.to (S.frozenTotal n))
        (initial.to (S.frozenScheme n)) (initial.to Y') (initial.to Y')
        (S.frozenStruct h n) (S.frozenι n ≫ S.resolutionDef19 n) F.baseMap h1 h2
      have hcomm' : q ≫ coprod.desc (S.frozenStruct h n) (S.frozenι n ≫ S.resolutionDef19 n)
          = p ≫ F.baseMap :=
        (congrArg (fun t : S.frozenTotal (n + 1) ⟶ Y => q ≫ t)
          (frozenStruct_succ_eq_desc S h n)).symm.trans hcomm
      exact isEmpty_of_hom_to_initial
        (h3.lift q p hcomm' ≫ coprod.desc (𝟙 (⊥_ Scheme.{u})) (𝟙 (⊥_ Scheme.{u})))

theorem isEmpty_frozenTotal_skipped (F : ChartBaseChange S S') (h : S.IsExtractionBlowup)
    (i : ℕ) (hlt : ∀ s, s < i → s < S.len)
    (hskip : ∀ s, s < i → ∀ j, j < S'.len → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.frozenTotal i) (p : P ⟶ Y')
    (hcomm : q ≫ S.frozenStruct h i = p ≫ F.baseMap) : IsEmpty ↥P :=
  isEmpty_frozenTotal_of_skipped F h i hlt hskip P q p hcomm

theorem isPullback_frozenUp_frozenStruct (F : ChartBaseChange S S') (h : S.IsExtractionBlowup)
    {a b : ℕ} (hab : a ≤ b) (hlt : ∀ s, a ≤ s → s < b → s < S.len)
    (hskip : ∀ s, a ≤ s → s < b → ∀ j, j < S'.len → F.reindex j ≠ s) {P : Scheme.{u}}
    (q : P ⟶ S.frozenTotal a) (p : P ⟶ Y')
    (hsq : IsPullback q p (S.frozenStruct h a) F.baseMap) :
    IsPullback (q ≫ S.frozenUp hab) p (S.frozenStruct h b) F.baseMap := by
  have main : ∀ (c : ℕ) (hac : a ≤ c),
      (∀ s, a ≤ s → s < c → s < S.len) →
      (∀ s, a ≤ s → s < c → ∀ j, j < S'.len → F.reindex j ≠ s) →
      IsPullback (q ≫ S.frozenUp hac) p (S.frozenStruct h c) F.baseMap := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ _
        have hself : S.frozenUp (Nat.le_refl a) = 𝟙 (S.frozenTotal a) := S.frozenUp_self a
        have final0 : IsPullback (q ≫ S.frozenUp (Nat.le_refl a)) p
            (S.frozenStruct h a) F.baseMap := by
          rw [hself, Category.comp_id]
          exact hsq
        exact final0
    | succ c hac ih =>
        intro hlt1 hskip1
        have ih' := ih (fun s h1 h2 => hlt1 s h1 (Nat.lt_succ_of_lt h2))
          (fun s h1 h2 => hskip1 s h1 (Nat.lt_succ_of_lt h2))
        have hc : c < S.len := hlt1 c hac (Nat.lt_succ_self c)
        have hsk : ∀ j, j < S'.len → F.reindex j ≠ c := hskip1 c hac (Nat.lt_succ_self c)
        have hF : ∀ (Q : Scheme.{u}) (cc : Q ⟶ S.frozenScheme c) (d : Q ⟶ Y'),
            cc ≫ S.frozenι c ≫ S.resolutionDef19 c = d ≫ F.baseMap → IsEmpty Q :=
          fun Q cc d hcomm => F.isEmpty_of_frozen_skipped_base c hc hsk Q cc d hcomm
        have hinl : S.frozenTotalInl c ≫ S.frozenStruct h (c + 1) = S.frozenStruct h c := by
          show S.frozenTotalInl c ≫ (coprod.inr : S.frozenTotal (c + 1) ⟶ S.totalSpace (c + 1)) ≫
              (S.rawSeq h).structMap (c + 1) = S.frozenStruct h c
          rw [BlowupSeq.structMap_succ, chartRawSeq_blowupMap]
          exact S.frozenTotalInl_inr_transition_assoc c ((S.rawSeq h).structMap c)
        have hinr : S.frozenTotalInr c ≫ S.frozenStruct h (c + 1) =
            S.frozenι c ≫ S.resolutionDef19 c := by
          have hkey := S.frozenStruct_frozenInto h c (c + 1) (Nat.lt_succ_self c)
          rw [S.frozenInto_self c] at hkey
          exact hkey
        have hdesc : (coprod.desc (S.frozenStruct h c) (S.frozenι c ≫ S.resolutionDef19 c) :
            S.frozenTotal c ⨿ S.frozenScheme c ⟶ Y) = S.frozenStruct h (c + 1) := by
          apply coprod.hom_ext
          · rw [coprod.inl_desc]
            exact hinl.symm
          · rw [coprod.inr_desc]
            exact hinr.symm
        have key1 : IsPullback ((q ≫ S.frozenUp hac) ≫ S.frozenTotalInl c) p
            (S.frozenStruct h (c + 1)) F.baseMap := by
          have key0 := isPullback_comp_inl_coprodDesc (q ≫ S.frozenUp hac) p
            (S.frozenStruct h c) F.baseMap (S.frozenι c ≫ S.resolutionDef19 c) ih' hF
          rw [hdesc] at key0
          exact key0
        have hup : S.frozenUp (Nat.le_succ_of_le hac) = S.frozenUp hac ≫ S.frozenTotalInl c :=
          S.frozenUp_succ hac
        have final : IsPullback (q ≫ S.frozenUp (Nat.le_succ_of_le hac)) p
            (S.frozenStruct h (c + 1)) F.baseMap := by
          rw [hup, ← Category.assoc]
          exact key1
        exact final
  exact main b hab hlt hskip

theorem isPullback_frozenCompare_struct (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len) :
    IsPullback (F.frozenCompare j hj) (S'.frozenι j ≫ S'.resolutionDef19 j)
      (S.frozenι (F.reindex j) ≫ S.resolutionDef19 (F.reindex j)) F.baseMap :=
  (F.isPullback_frozenCompare j hj).paste_vert (F.isPullback_aliveStruct j hj.le)

def frozenTotalCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ), j ≤ S'.len → (S'.frozenTotal j ⟶ S.frozenTotal (F.reindex j))
  | 0, _ => eqToHom S'.frozenTotal_zero ≫ initial.to (S.frozenTotal (F.reindex 0))
  | (j + 1), hj =>
      eqToHom (S'.frozenTotal_succ j) ≫
        coprod.desc
          (frozenTotalCompare F j (Nat.le_of_succ_le hj) ≫ S.frozenUp (F.reindex_le_succ j hj))
          (F.frozenCompare j (by omega) ≫
            S.frozenInto (F.reindex j) (F.reindex (j + 1)) (F.reindex_lt_succ_of_le j hj))

private theorem frozenTotalCompare_succ_eq (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.len) :
    F.frozenTotalCompare (n + 1) hj =
      coprod.desc
        (F.frozenTotalCompare n (Nat.le_of_succ_le hj) ≫ S.frozenUp (F.reindex_le_succ n hj))
        (F.frozenCompare n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
          S.frozenInto (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ_of_le n hj)) := by
  have h0 : F.frozenTotalCompare (n + 1) hj =
      eqToHom (S'.frozenTotal_succ n) ≫
        coprod.desc
          (F.frozenTotalCompare n (Nat.le_of_succ_le hj) ≫ S.frozenUp (F.reindex_le_succ n hj))
          (F.frozenCompare n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
            S.frozenInto (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ_of_le n hj)) := rfl
  have hid : eqToHom (S'.frozenTotal_succ n) = 𝟙 (S'.frozenTotal (n + 1)) := eqToHom_refl _ _
  rw [h0, hid]
  exact Category.id_comp _

private theorem inl_frozenTotalCompare (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.len) :
    S'.frozenTotalInl n ≫ F.frozenTotalCompare (n + 1) hj =
      F.frozenTotalCompare n (Nat.le_of_succ_le hj) ≫ S.frozenUp (F.reindex_le_succ n hj) := by
  rw [frozenTotalCompare_succ_eq F n hj]
  exact coprod.inl_desc _ _

private theorem inr_frozenTotalCompare (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.len) :
    S'.frozenTotalInr n ≫ F.frozenTotalCompare (n + 1) hj =
      F.frozenCompare n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
        S.frozenInto (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ_of_le n hj) := by
  rw [frozenTotalCompare_succ_eq F n hj]
  exact coprod.inr_desc _ _

private theorem frozenInto_frozenTotalCompare_of_le (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ) (hj : j ≤ S'.len) (s : ℕ) (hs : s < j),
      S'.frozenInto s j hs ≫ F.frozenTotalCompare j hj =
        F.frozenCompare s (lt_of_lt_of_le hs hj) ≫
          S.frozenInto (F.reindex s) (F.reindex j) (F.reindex_lt_reindex hs hj) := by
  intro j
  induction j with
  | zero =>
      intro hj s hs
      exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
      intro hj s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [S'.frozenInto_succ_of_lt s n hlt, Category.assoc,
          inl_frozenTotalCompare F n hj, ← Category.assoc,
          ih (Nat.le_of_succ_le hj) s hlt, Category.assoc, S.frozenInto_frozenUp]
      · subst heq
        rw [S'.frozenInto_self s, inr_frozenTotalCompare F s hj]

theorem frozenInto_frozenTotalCompare (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.len)
    (s : ℕ) (hs : s < j) :
    S'.frozenInto s j hs ≫ F.frozenTotalCompare j hj =
      F.frozenCompare s (lt_of_lt_of_le hs hj) ≫
        S.frozenInto (F.reindex s) (F.reindex j) (F.reindex_lt_reindex hs hj) :=
  frozenInto_frozenTotalCompare_of_le F j hj s hs

private theorem inl_comp_frozenUp (T : ChartSetup k Y pY) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inl : T.frozenTotal c ⟶ T.frozenTotal c ⨿ T.frozenScheme c) ≫ T.frozenUp hcb =
      T.frozenUp (Nat.le_of_succ_le hcb) := by
  refine T.frozenTotal_hom_ext c (fun s hs => ?_)
  have h1 := T.frozenInto_frozenTotalInl_frozenUp s c b hs hcb
  have h2 := T.frozenInto_frozenUp hs (Nat.le_of_succ_le hcb)
  exact h1.trans h2.symm

private theorem inr_comp_frozenUp (T : ChartSetup k Y pY) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inr : T.frozenScheme c ⟶ T.frozenTotal c ⨿ T.frozenScheme c) ≫ T.frozenUp hcb =
      T.frozenInto c b hcb :=
  T.frozenTotalInr_frozenUp c b hcb

private theorem isPullback_of_fst_eq {P X Z W : Scheme.{u}} {f f' : P ⟶ X} {g : P ⟶ Z}
    {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hp : IsPullback f' g q u) : IsPullback f g q u := by
  subst hf
  exact hp

private theorem isPullback_of_fst_snd_eq {P X Z W : Scheme.{u}} {f f' : P ⟶ X}
    {g g' : P ⟶ Z} {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hg : g = g')
    (hp : IsPullback f' g' q u) : IsPullback f g q u := by
  subst hf
  subst hg
  exact hp

private theorem isPullback_of_snd_map_eq {P X Z W : Scheme.{u}} {f : P ⟶ X} {g g' : P ⟶ Z}
    {q q' : X ⟶ W} {u : Z ⟶ W} (hg : g = g') (hq : q = q')
    (hp : IsPullback f g' q' u) : IsPullback f g q u := by
  subst hg
  subst hq
  exact hp

theorem isPullback_frozenTotalCompare (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup) (j : ℕ) (hj : j ≤ S'.len) :
    IsPullback (F.frozenTotalCompare j hj) (S'.frozenStruct h' j)
      (S.frozenStruct h (F.reindex j)) F.baseMap := by
  have main : ∀ (m : ℕ) (hm : m ≤ S'.len),
      IsPullback (F.frozenTotalCompare m hm) (S'.frozenStruct h' m)
        (S.frozenStruct h (F.reindex m)) F.baseMap := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hI : IsInitial (S'.frozenTotal 0) := initialIsInitial
        have hlen : F.reindex 0 ≤ S.len := F.reindex_le (Nat.zero_le S'.len)
        have hempty : ∀ (P : Scheme.{u}) (a : P ⟶ S.frozenTotal (F.reindex 0)) (b : P ⟶ Y'),
            a ≫ S.frozenStruct h (F.reindex 0) = b ≫ F.baseMap → IsEmpty ↥P := by
          intro P a b hcomm
          exact F.isEmpty_frozenTotal_skipped h (F.reindex 0)
            (fun s hs => lt_of_lt_of_le hs hlen)
            (fun s hs j' hj' => F.reindex_ne_of_lt_reindex_zero s hs j' hj') P a b hcomm
        have hpb :=
          isPullback_initial_of_isEmpty (S.frozenStruct h (F.reindex 0)) F.baseMap hempty
        have e1 : F.frozenTotalCompare 0 hm = initial.to (S.frozenTotal (F.reindex 0)) :=
          hI.hom_ext _ _
        have e2 : S'.frozenStruct h' 0 = initial.to Y' := hI.hom_ext _ _
        exact isPullback_of_fst_snd_eq e1 e2 hpb
    | succ n ih =>
        intro hm
        have hn : n ≤ S'.len := Nat.le_of_succ_le hm
        have hnlt : n < S'.len := hm
        have hab : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindex_lt_succ n hnlt
        have hlen : F.reindex (n + 1) ≤ S.len := F.reindex_le hm
        have hcop := isPullback_coprodMap_coprodDesc (F.frozenTotalCompare n hn)
          (F.frozenCompare n hnlt) (S'.frozenStruct h' n) (S'.frozenι n ≫ S'.resolutionDef19 n)
          (S.frozenStruct h (F.reindex n))
          (S.frozenι (F.reindex n) ≫ S.resolutionDef19 (F.reindex n)) F.baseMap (ih hn)
          (F.isPullback_frozenCompare_struct n hnlt)
        have hcop2 : IsPullback
            (coprod.map (F.frozenTotalCompare n hn) (F.frozenCompare n hnlt))
            (S'.frozenStruct h' (n + 1)) (S.frozenStruct h (F.reindex n + 1)) F.baseMap :=
          isPullback_of_snd_map_eq (frozenStruct_succ_eq_desc S' h' n)
            (frozenStruct_succ_eq_desc S h (F.reindex n)) hcop
        have hstep := F.isPullback_frozenUp_frozenStruct h hab
          (fun s _ hs2 => lt_of_lt_of_le hs2 hlen)
          (fun s hs1 hs2 j' hj' => F.reindex_ne_of_between n hnlt s (by omega) hs2 j' hj')
          (coprod.map (F.frozenTotalCompare n hn) (F.frozenCompare n hnlt))
          (S'.frozenStruct h' (n + 1)) hcop2
        have hE : F.frozenTotalCompare (n + 1) hm =
            coprod.map (F.frozenTotalCompare n hn) (F.frozenCompare n hnlt) ≫
              S.frozenUp hab := by
          refine S'.frozenTotal_succ_hom_ext n ?_ ?_
          · exact (inl_frozenTotalCompare F n hm).trans
              ((coprod.inl_map_assoc (F.frozenTotalCompare n hn)
                  (F.frozenCompare n hnlt) (S.frozenUp hab)).trans
                (congrArg
                  (fun t : (S.frozenTotal (F.reindex n) ⟶ S.frozenTotal (F.reindex (n + 1))) =>
                    F.frozenTotalCompare n hn ≫ t)
                  (inl_comp_frozenUp S hab))).symm
          · exact (inr_frozenTotalCompare F n hm).trans
              ((coprod.inr_map_assoc (F.frozenTotalCompare n hn)
                  (F.frozenCompare n hnlt) (S.frozenUp hab)).trans
                (congrArg
                  (fun t : (S.frozenScheme (F.reindex n) ⟶ S.frozenTotal (F.reindex (n + 1))) =>
                    F.frozenCompare n hnlt ≫ t)
                  (inr_comp_frozenUp S hab))).symm
        exact isPullback_of_fst_eq hE hstep
  exact main j hj

def totalCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.len) :
    S'.totalSpace j ⟶ S.totalSpace (F.reindex j) :=
  coprod.map (F.descentDef3 j hj) (F.frozenTotalCompare j hj)

theorem totalCompare_eq (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.len) :
    F.totalCompare j hj = coprod.map (F.descentDef3 j hj) (F.frozenTotalCompare j hj) := rfl

theorem inl_totalCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.len) :
    (coprod.inl : S'.resolutionDef17 j ⟶ S'.totalSpace j) ≫ F.totalCompare j hj =
      F.descentDef3 j hj ≫
        (coprod.inl : S.resolutionDef17 (F.reindex j) ⟶ S.totalSpace (F.reindex j)) := by
  simp [ChartBaseChange.totalCompare]

theorem frozenInto_inr_totalCompare (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.len)
    (s : ℕ) (hs : s < j) :
    S'.frozenInto s j hs ≫ (coprod.inr : S'.frozenTotal j ⟶ S'.totalSpace j) ≫
        F.totalCompare j hj =
      F.frozenCompare s (lt_of_lt_of_le hs hj) ≫
        S.frozenInto (F.reindex s) (F.reindex j) (F.reindex_lt_reindex hs hj) ≫
          (coprod.inr : S.frozenTotal (F.reindex j) ⟶ S.totalSpace (F.reindex j)) := by
  rw [F.totalCompare_eq j hj, coprod.inr_map, ← Category.assoc,
    F.frozenInto_frozenTotalCompare j hj s hs, Category.assoc]

theorem flat_totalCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup)
    (j : ℕ) (hj : j ≤ S'.len) : AlgebraicGeometry.Flat (F.totalCompare j hj) := by
  have hsq := isPullback_coprodMap_coprodDesc (F.descentDef3 j hj) (F.frozenTotalCompare j hj)
    (S'.resolutionDef19 j) (S'.frozenStruct h' j) (S.resolutionDef19 (F.reindex j))
    (S.frozenStruct h (F.reindex j)) F.baseMap (F.isPullback_aliveStruct j hj)
    (F.isPullback_frozenTotalCompare h h' j hj)
  have hflat : AlgebraicGeometry.Flat F.baseMap := F.flat_baseMap
  rw [F.totalCompare_eq j hj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip hflat

theorem isPullback_totalCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup)
    (j : ℕ) (hj : j ≤ S'.len) :
    IsPullback (F.totalCompare j hj) ((S'.rawSeq h').structMap j)
      ((S.rawSeq h).structMap (F.reindex j)) F.baseMap := by
  have key := isPullback_coprodMap_coprodDesc (F.descentDef3 j hj)
    (F.frozenTotalCompare j hj) (S'.resolutionDef19 j) (S'.frozenStruct h' j)
    (S.resolutionDef19 (F.reindex j)) (S.frozenStruct h (F.reindex j)) F.baseMap
    (F.isPullback_aliveStruct j hj) (F.isPullback_frozenTotalCompare h h' j hj)
  rw [S'.coprodDesc_frozenStruct h' j, S.coprodDesc_frozenStruct h (F.reindex j)] at key
  rw [F.totalCompare_eq j hj]
  exact key

end ChartBaseChange

end Hironaka

end
