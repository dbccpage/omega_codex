import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.ChartCenterFlat
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFlatCompare
import Gln.AlgebraicGeometry.Resolution.Descent.ChartFrozenFlat
import Gln.AlgebraicGeometry.Resolution.Descent.ChartTotalFlat
import Gln.AlgebraicGeometry.Resolution.Descent.FlatBaseChangeSeq
import Gln.AlgebraicGeometry.Resolution.Descent.FlatTopology
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.WeakPullbackSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartTowers
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace ChartBaseChange

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']
  {S : ChartSetup k Y pY} {S' : ChartSetup k' Y' pY'}

private theorem congr_hom_apply {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem levelMap_succ_down (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.levelMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.ambientSeq.down hσ =
      S'.blowdown j ≫ F.levelMap j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.reindex_lt_succ j hj
  have key : S.ambientSeq.down hσ' ≫ S.blowdown (F.reindex j) = S.ambientSeq.down hσ := by
    rw [show S.blowdown (F.reindex j) = S.ambientSeq.down (Nat.le_succ (F.reindex j)) from
        S.ambientSeq.blowupMap_eq_down _, S.ambientSeq.down_trans]
  have hw := (F.isPullback_step j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem aliveCompare_succ_aliveDown (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.descentDef3 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.resolutionDef10 hσ =
      S'.resolutionDef14 j ≫ F.descentDef3 j (le_of_lt hj) := by
  have : Mono (S.resolutionDef21 (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.resolutionDef21 (F.reindex j))]
  have e1 : (F.descentDef3 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.resolutionDef10 hσ) ≫
        S.resolutionDef21 (F.reindex j)
      = S'.resolutionDef21 (j + 1) ≫ (S'.blowdown j ≫ F.levelMap j (le_of_lt hj)) := by
    rw [Category.assoc, S.aliveDown_aliveι, ← Category.assoc, F.aliveCompare_comp,
      Category.assoc, F.levelMap_succ_down j hj hσ]
  have e2 : (S'.resolutionDef14 j ≫ F.descentDef3 j (le_of_lt hj)) ≫ S.resolutionDef21 (F.reindex j)
      = S'.resolutionDef21 (j + 1) ≫ (S'.blowdown j ≫ F.levelMap j (le_of_lt hj)) := by
    rw [Category.assoc, F.aliveCompare_comp, ← Category.assoc, S'.aliveMap_comp, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem inr_totalCompare (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.len) :
    (coprod.inr : S'.frozenTotal j ⟶ S'.totalSpace j) ≫ F.totalCompare j hj =
      F.frozenTotalCompare j hj ≫
        (coprod.inr : S.frozenTotal (F.reindex j) ⟶ S.totalSpace (F.reindex j)) := by
  simp [ChartBaseChange.totalCompare]

private theorem totalCompare_transition (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.len)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.transition j ≫ F.totalCompare j (le_of_lt hj) =
      F.totalCompare (j + 1) (Nat.succ_le_of_lt hj) ≫ S.totalDown hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.resolutionDef17 (j + 1) ⟶ S'.totalSpace (j + 1)) ≫
          (S'.transition j ≫ F.totalCompare j (le_of_lt hj))
        = S'.resolutionDef14 j ≫ F.descentDef3 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.inl_transition, Category.assoc, F.inl_totalCompare]
    have e2 : (coprod.inl : S'.resolutionDef17 (j + 1) ⟶ S'.totalSpace (j + 1)) ≫
          (F.totalCompare (j + 1) (Nat.succ_le_of_lt hj) ≫ S.totalDown hσ)
        = S'.resolutionDef14 j ≫ F.descentDef3 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.inl_totalCompare, Category.assoc, S.inl_totalDown,
        ← Category.assoc, F.aliveCompare_succ_aliveDown j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.frozenTotal_hom_ext (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.frozenInto_inr_totalCompare (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.frozenInto_inr_totalCompare j (le_of_lt hj) s hlt
      have h2 := S.frozenInto_frozenUp (F.reindex_lt_reindex hlt (le_of_lt hj)) hσ
      have h3 := S.frozenUp_inr_totalDown hσ
      have h6 := S'.frozenTotalInl_inr_transition_assoc j (F.totalCompare j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.frozenInto_succ_of_lt s j hlt]
      simp only [Category.assoc]
      rw [h6, h4, h3]
    · subst heq
      have h1 := F.frozenInto_inr_totalCompare (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.frozenInto_inr_totalDown hσ (le_refl (F.reindex s))
          (F.reindex_lt_succ s hj), S.aliveDown_self]
      rw [S'.frozenInto_self s]
      simp only [Category.id_comp]
      rw [S'.frozenTotalInr_inr_transition_assoc s (F.totalCompare s (le_of_lt hj)),
        F.inl_totalCompare, F.frozenCompare_comp_assoc s hj coprod.inl]

private theorem totalCenter_comap (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.len) :
    S'.totalCenter i = (S.totalCenter (F.reindex i)).comap (F.totalCompare i hi.le) := by
  apply Hironaka.idealSheafData_ext_coprod
  · have l1 : (S'.totalCenter i).comap
        (coprod.inl : S'.resolutionDef17 i ⟶ S'.totalSpace i) = S'.resolutionDef9 i := by
      rw [S'.totalCenter_eq, Hironaka.ker_comp_coprod_inl_comap_inl,
        Scheme.IdealSheafData.ker_subschemeι]
    have l2 : (S.totalCenter (F.reindex i)).comap
        (coprod.inl : S.resolutionDef17 (F.reindex i) ⟶ S.totalSpace (F.reindex i))
        = S.resolutionDef9 (F.reindex i) := by
      rw [S.totalCenter_eq, Hironaka.ker_comp_coprod_inl_comap_inl,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.inl_totalCompare,
      Scheme.IdealSheafData.comap_comp, l2, ← F.aliveCenter_eq_comap i hi]
  · have r1 : (S'.totalCenter i).comap
        (coprod.inr : S'.frozenTotal i ⟶ S'.totalSpace i) = ⊤ := by
      rw [S'.totalCenter_eq]
      exact Hironaka.ker_comp_coprod_inl_comap_inr _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.inr_totalCompare,
      Scheme.IdealSheafData.comap_comp, S.totalCenter_eq,
      Hironaka.ker_comp_coprod_inl_comap_inr]
    simp

private theorem center_skipped (F : ChartBaseChange S S') (h : S.IsExtractionBlowup) (i : ℕ)
    (hi : i < S.len) (hskip : ∀ j, j < S'.len → F.reindex j ≠ i) :
    ((S.rawSeq h).center i).comap (pullback.snd F.baseMap ((S.rawSeq h).structMap i)) = ⊤ := by
  rw [Hironaka.ChartSetup.rawSeq_center]
  apply Hironaka.comap_eq_top_of_notMem_support
  intro x hx
  rw [S.totalCenter_eq] at hx
  have hmem : (pullback.snd F.baseMap ((S.rawSeq h).structMap i)) x ∈
      closure (Set.range
        (⇑((S.resolutionDef9 i).subschemeι ≫
          (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.resolutionDef9 i).subschemeι ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)))
      ⊆ (⇑(coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) ''
        (↑(S.resolutionDef9 i).support : Set (S.resolutionDef17 i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.resolutionDef9 i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)
  have hsupclosed : IsClosed (↑(S.resolutionDef9 i).support : Set (S.resolutionDef17 i)) :=
    (S.resolutionDef9 i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) ''
      (↑(S.resolutionDef9 i).support : Set (S.resolutionDef17 i))) :=
    hce.isClosedMap _ hsupclosed
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have ha2 : (S.resolutionDef21 i) a ∈ (↑(S.ambientCenter i).support : Set (S.level i)) :=
    S.support_aliveCenter_subset_preimage i ha
  set b := (pullback.fst F.baseMap ((S.rawSeq h).structMap i)) x with hb
  have hcond := congr_hom_apply (pullback.condition (f := F.baseMap)
    (g := (S.rawSeq h).structMap i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hcond
  have hstr : ((S.rawSeq h).structMap i) ((coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) a)
      = (S.resolutionDef19 i) a :=
    congr_hom_apply (Hironaka.chartRawSeq_inl_structMap S h i) a
  have hemb := congr_hom_apply F.isPullback_emb.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hemb
  have hae := congr_hom_apply (S.aliveStruct_emb i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have hcompat : F.ambientMap (S'.emb b) = (S.ambientSeq.structMap i) ((S.resolutionDef21 i) a) := by
    rw [← hemb, ← hae, ← hstr, hax, ← hcond]
  obtain ⟨z, hz1, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.resolutionDef21 i) a) hcompat
  have hcs := F.comap_center_skipped i hi (fun j hj => hskip j hj)
    (pullback F.ambientMap (S.ambientSeq.structMap i))
    (pullback.snd F.ambientMap (S.ambientSeq.structMap i))
    (pullback.fst F.ambientMap (S.ambientSeq.structMap i))
    ((IsPullback.of_hasPullback F.ambientMap (S.ambientSeq.structMap i)).flip)
  have hz0 : (pullback.snd F.ambientMap (S.ambientSeq.structMap i)) z ∈
      (S.ambientCenter i).support := by
    rw [hz2]; exact ha2
  have hz : z ∈ ((S.ambientCenter i).comap
      (pullback.snd F.ambientMap (S.ambientSeq.structMap i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hz0
  rw [hcs] at hz
  simp at hz
  exact hz

private def rawIso (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup)
    (i : ℕ) (hi : i ≤ (S'.rawSeq h').length) :
    (S'.rawSeq h').obj i ≅ pullback F.baseMap ((S.rawSeq h).structMap (F.reindex i)) :=
  ((F.isPullback_totalCompare h h' i
    (by rwa [Hironaka.ChartSetup.rawSeq_length] at hi)).flip).isoPullback

private theorem rawIso_hom_fst (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup)
    (i : ℕ) (hi : i ≤ (S'.rawSeq h').length) :
    (F.rawIso h h' i hi).hom ≫ pullback.fst F.baseMap ((S.rawSeq h).structMap (F.reindex i))
      = (S'.rawSeq h').structMap i :=
  IsPullback.isoPullback_hom_fst _

private theorem rawIso_hom_snd (F : ChartBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup)
    (i : ℕ) (hi : i ≤ (S'.rawSeq h').length) :
    (F.rawIso h h' i hi).hom ≫ pullback.snd F.baseMap ((S.rawSeq h).structMap (F.reindex i))
      = F.totalCompare i (by rwa [Hironaka.ChartSetup.rawSeq_length] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem isWeakPullbackSeq_rawSeq (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup) :
    IsWeakPullbackSeq F.baseMap (S'.rawSeq h') (S.rawSeq h) := by
  refine ⟨F.reindex, fun i hi => F.rawIso h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Hironaka.ChartSetup.rawSeq_length] at hi ⊢
    exact F.reindex_lt i hi
  · intro i j hj hij
    rw [Hironaka.ChartSetup.rawSeq_length] at hj
    exact F.reindex_lt_of_lt hij hj
  · rw [Hironaka.ChartSetup.rawSeq_length, Hironaka.ChartSetup.rawSeq_length]
    exact F.reindex_len
  · intro i hi hns
    have hi' : i < S.len := by rwa [Hironaka.ChartSetup.rawSeq_length] at hi
    have hskip : ∀ j, j < S'.len → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [Hironaka.ChartSetup.rawSeq_length], he⟩
    rintro ⟨x, hx⟩
    rw [F.center_skipped h i hi' hskip] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.rawIso_hom_fst h h' i hi
  · intro i hi hr
    have hi' : i < S'.len := by rwa [Hironaka.ChartSetup.rawSeq_length] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.rawIso_hom_fst, Category.assoc,
        BlowupSeq.pullbackMap_comp_fst, F.rawIso_hom_fst,
        BlowupSeq.blowupMap_eq_down, BlowupSeq.structMap_down]
    · rw [Category.assoc, F.rawIso_hom_snd, Category.assoc,
        BlowupSeq.pullbackMap_comp_snd, ← Category.assoc, F.rawIso_hom_snd,
        Hironaka.chartRawSeq_blowupMap, Hironaka.chartRawSeq_down]
      exact F.totalCompare_transition i hi' hr
  · intro i hi
    have hi' : i < S'.len := by rwa [Hironaka.ChartSetup.rawSeq_length] at hi
    rw [F.rawIso_hom_snd, Hironaka.ChartSetup.rawSeq_center, Hironaka.ChartSetup.rawSeq_center]
    exact F.totalCenter_comap i hi'

theorem isPullbackSeq_prunedSeq (F : ChartBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.IsExtractionBlowup) (h' : S'.IsExtractionBlowup) :
    IsPullbackSeq F.baseMap (S'.prunedSeq h') (S.prunedSeq h) :=
  (F.isWeakPullbackSeq_rawSeq h h').prune_isPullbackSeq

end ChartBaseChange

end Hironaka

end
