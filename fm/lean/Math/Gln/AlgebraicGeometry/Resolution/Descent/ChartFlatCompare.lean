import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransformOffCenter
import Gln.AlgebraicGeometry.Resolution.Charts.StrictTransformFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.PullbackSeqLevels
import Gln.AlgebraicGeometry.Resolution.ForMathlib.KerFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']

structure ChartBaseChange (S : ChartSetup k Y pY) (S' : ChartSetup k' Y' pY') where
  ambientMap : S'.ambient ⟶ S.ambient
  flat_ambientMap : AlgebraicGeometry.Flat ambientMap
  baseMap : Y' ⟶ Y
  isPullback_emb : IsPullback baseMap S'.emb S.emb ambientMap
  reindex : ℕ → ℕ
  levelMap : ∀ j : ℕ, j ≤ S'.len → (S'.level j ⟶ S.level (reindex j))
  reindex_lt : ∀ j : ℕ, j < S'.len → reindex j < S.len
  reindex_lt_succ : ∀ j : ℕ, j < S'.len → reindex j < reindex (j + 1)
  reindex_len : reindex S'.len = S.len
  isPullback_level : ∀ (j : ℕ) (hj : j ≤ S'.len),
    IsPullback (levelMap j hj) (S'.ambientSeq.structMap j)
      (S.ambientSeq.structMap (reindex j)) ambientMap
  isPullback_down : ∀ (j : ℕ) (hj : j ≤ S'.len) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.len → reindex j' ≠ m) →
    IsPullback (levelMap j hj ≫ S.ambientSeq.down hi) (S'.ambientSeq.structMap j)
      (S.ambientSeq.structMap i) ambientMap
  isPullback_step : ∀ (j : ℕ) (hj : j < S'.len) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (levelMap (j + 1) (Nat.succ_le_of_lt hj) ≫ S.ambientSeq.down hσ)
      (S'.blowdown j) (S.blowdown (reindex j)) (levelMap j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.len),
    S'.ambientCenter j = (S.ambientCenter (reindex j)).comap (levelMap j (Nat.le_of_lt hj))
  comap_center_skipped : ∀ i, i < S.len → (∀ j, j < S'.len → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.level i) (p : P ⟶ S'.ambient),
      IsPullback q p (S.ambientSeq.structMap i) ambientMap → (S.ambientCenter i).comap q = ⊤

namespace ChartBaseChange

variable {S : ChartSetup k Y pY} {S' : ChartSetup k' Y' pY'}

instance instFlatAmbientMap (F : ChartBaseChange S S') :
    AlgebraicGeometry.Flat F.ambientMap := F.flat_ambientMap

private theorem apply_lt_apply_of_lt_succ
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem reindex_lt_of_lt (F : ChartBaseChange S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.len) :
    F.reindex i < F.reindex j :=
  apply_lt_apply_of_lt_succ (σ := F.reindex) (N := S'.len)
    F.reindex_lt_succ j hj i hij

theorem reindex_le (F : ChartBaseChange S S') {j : ℕ} (hj : j ≤ S'.len) :
    F.reindex j ≤ S.len := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.reindex_len
  · exact le_of_lt (F.reindex_lt j h)

theorem flat_levelMap (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    AlgebraicGeometry.Flat (F.levelMap j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.isPullback_level j hj).flip F.flat_ambientMap

theorem smooth_levelMap (F : ChartBaseChange S S') [AlgebraicGeometry.Smooth F.ambientMap]
    (j : ℕ) (hj : j ≤ S'.len) :
    AlgebraicGeometry.Smooth (F.levelMap j hj) := by
  have hsq : IsPullback (F.levelMap j hj) (S'.ambientSeq.structMap j)
      (S.ambientSeq.structMap (F.reindex j)) F.ambientMap := F.isPullback_level j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem reindex_ne_of_lt_reindex_zero (F : ChartBaseChange S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.len) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.reindex_lt_of_lt h0 (le_of_lt hj))
  omega

theorem reindex_ne_of_between (F : ChartBaseChange S S') (j : ℕ) (hj : j < S'.len) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.len) :
    F.reindex j' ≠ m := by
  intro hEq
  rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.reindex_lt_of_lt h (le_of_lt hj))
      · have hjj : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst hjj
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le hge with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.reindex_lt_of_lt h (le_of_lt hj'))
    omega

private theorem aliveIdeal_comap_down_eq (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.len → F.reindex j' ≠ m) →
      (S.resolutionDef11 i).comap (F.levelMap j hj ≫ S.ambientSeq.down hi)
        = (S.resolutionDef11 (F.reindex j)).comap (F.levelMap j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have hie : i = F.reindex j := by omega
      subst hie
      rw [S.ambientSeq.down_self hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum hskip
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.len := F.reindex_le hj
      have hiS : i + 1 ≤ S.len := le_trans hi1 hlen
      have := S.isNoetherian_level (i + 1) hiS
      have hIH := ih (i + 1) hi1 (by omega)
        (fun m hm hm2 j' hj' => hskip m (by omega) hm2 j' hj')
      have hdown : S.ambientSeq.down hi1 ≫ S.blowdown i = S.ambientSeq.down hi := by
        have h := S.ambientSeq.down_trans (Nat.le_succ i) hi1
        rw [← S.ambientSeq.blowupMap_eq_down] at h
        exact h
      have htop : (S.ambientCenter i).comap (F.levelMap j hj ≫ S.ambientSeq.down hi) = ⊤ :=
        F.comap_center_skipped i (by omega) (fun j' hj' => hskip i le_rfl (by omega) j' hj')
          (S'.level j) (F.levelMap j hj ≫ S.ambientSeq.down hi)
          (S'.ambientSeq.structMap j) (F.isPullback_down j hj i hi hskip)
      have hg : ((S.ambientCenter i).comap (S.blowdown i)).comap
          (F.levelMap j hj ≫ S.ambientSeq.down hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, hdown]
        exact htop
      have hst := strictTransform_comap_of_comap_center_eq_top (S.blowdown i)
        (S.ambientCenter i) (S.resolutionDef11 i) (F.levelMap j hj ≫ S.ambientSeq.down hi1) hg
      rw [← hIH, S.aliveIdeal_succ i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        hdown]

theorem aliveIdeal_eq_comap (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    S'.resolutionDef11 j = (S.resolutionDef11 (F.reindex j)).comap (F.levelMap j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have hskip : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.len → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.reindex_ne_of_lt_reindex_zero m hm j' hj'
      have hkey := aliveIdeal_comap_down_eq F 0 hj (F.reindex 0) 0 h0 (by omega) hskip
      have hlev : IsPullback (F.levelMap 0 hj ≫ S.ambientSeq.down h0)
          (S'.ambientSeq.structMap 0) (S.ambientSeq.structMap 0) F.ambientMap :=
        F.isPullback_down 0 hj 0 h0 hskip
      have hcomm : S'.ambientSeq.isoZero.inv ≫ (F.levelMap 0 hj ≫ S.ambientSeq.down h0)
          = F.ambientMap ≫ S.ambientSeq.isoZero.inv := by
        have h1 := hlev.w
        rw [S.ambientSeq.structMap_zero, S'.ambientSeq.structMap_zero] at h1
        have h2 : (S'.ambientSeq.isoZero.inv ≫ (F.levelMap 0 hj ≫ S.ambientSeq.down h0)) ≫
            S.ambientSeq.isoZero.hom
            = (F.ambientMap ≫ S.ambientSeq.isoZero.inv) ≫ S.ambientSeq.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.ambientSeq.isoZero.hom).mp h2
      have hD : IsPullback F.ambientMap S'.ambientSeq.isoZero.inv S.ambientSeq.isoZero.inv
          (F.levelMap 0 hj ≫ S.ambientSeq.down h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.baseMap (S'.emb ≫ S'.ambientSeq.isoZero.inv)
          (S.emb ≫ S.ambientSeq.isoZero.inv) (F.levelMap 0 hj ≫ S.ambientSeq.down h0) :=
        F.isPullback_emb.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.ambientSeq.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.ambientSeq.isoZero.inv) :=
        quasiCompact_of_isPullback hC
      have : AlgebraicGeometry.Flat (F.levelMap 0 hj ≫ S.ambientSeq.down h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) hlev.flip inferInstance
      rw [← hkey, S'.aliveIdeal_zero, S.aliveIdeal_zero]
      exact ker_eq_comap_ker_of_isPullback hC
  | succ n ih =>
      intro hj
      have hn : n < S'.len := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.len := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindex_lt_succ n hn
      have hlen : F.reindex (n + 1) ≤ S.len := F.reindex_le hj
      have hIH := ih hnle
      have hcenter : S'.ambientCenter n
          = (S.ambientCenter (F.reindex n)).comap (F.levelMap n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.levelMap n hnle) := F.flat_levelMap n hnle
      have := S.isNoetherian_level (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.isNoetherian_level (n + 1) hj
      have hst := comap_strictTransform_of_flat_of_isLocallyNoetherian
        (S.blowdown (F.reindex n)) (F.levelMap n hnle) (S'.blowdown n)
        (F.levelMap (n + 1) hj ≫ S.ambientSeq.down hσ)
        (F.isPullback_step n hn hσ) (S.ambientCenter (F.reindex n))
        (S.resolutionDef11 (F.reindex n))
        (S.ambientSeq.isBlowup_blowupMap (F.reindex n) (F.reindex_lt n hn))
      have hbet : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.len → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.reindex_ne_of_between n hn m (by omega) h2 j' hj'
      have hkey := aliveIdeal_comap_down_eq F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) hbet
      rw [← hkey, S.aliveIdeal_succ (F.reindex n), hst, ← hIH, ← hcenter]
      exact S'.aliveIdeal_succ n

private theorem exists_iso_of_mono_of_comp_eq
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem exists_iso_subscheme_ker
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have hker : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq hker.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq hker
  exact exists_iso_of_mono_of_comp_eq g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem exists_isPullback_subscheme_of_ker_eq
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (hJ : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst hJ
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := exists_iso_subscheme_ker (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem exists_aliveCompare (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    ∃ g : S'.resolutionDef17 j ⟶ S.resolutionDef17 (F.reindex j),
      g ≫ S.resolutionDef21 (F.reindex j) = S'.resolutionDef21 j ≫ F.levelMap j hj ∧
        IsPullback g (S'.resolutionDef21 j) (S.resolutionDef21 (F.reindex j)) (F.levelMap j hj) := by
  have hJ : S'.resolutionDef11 j
      = Scheme.Hom.ker (pullback.fst (F.levelMap j hj)
          (S.resolutionDef11 (F.reindex j)).subschemeι) := F.aliveIdeal_eq_comap j hj
  exact exists_isPullback_subscheme_of_ker_eq (F.levelMap j hj)
    (S.resolutionDef11 (F.reindex j)) (S'.resolutionDef11 j) hJ

def descentDef3 (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    S'.resolutionDef17 j ⟶ S.resolutionDef17 (F.reindex j) :=
  (F.exists_aliveCompare j hj).choose

theorem aliveCompare_comp (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    F.descentDef3 j hj ≫ S.resolutionDef21 (F.reindex j) = S'.resolutionDef21 j ≫ F.levelMap j hj :=
  (F.exists_aliveCompare j hj).choose_spec.1

theorem isPullback_aliveCompare (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    IsPullback (F.descentDef3 j hj) (S'.resolutionDef21 j) (S.resolutionDef21 (F.reindex j))
      (F.levelMap j hj) :=
  (F.exists_aliveCompare j hj).choose_spec.2

theorem flat_aliveCompare (F : ChartBaseChange S S') (j : ℕ) (hj : j ≤ S'.len) :
    AlgebraicGeometry.Flat (F.descentDef3 j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.isPullback_aliveCompare j hj).flip (F.flat_levelMap j hj)

theorem smooth_aliveCompare (F : ChartBaseChange S S') [AlgebraicGeometry.Smooth F.ambientMap]
    (j : ℕ) (hj : j ≤ S'.len) :
    AlgebraicGeometry.Smooth (F.descentDef3 j hj) := by
  have : AlgebraicGeometry.Smooth (F.levelMap j hj) := F.smooth_levelMap j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.isPullback_aliveCompare j hj).flip inferInstance

end ChartBaseChange

def chartBaseChangeOfPullbackSeq (S : ChartSetup k Y pY) (S' : ChartSetup k' Y' pY')
    (f : S'.ambient ⟶ S.ambient) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : IsPullbackSeq f S'.ambientSeq S.ambientSeq) :
    ChartBaseChange S S' where
  ambientMap := f
  flat_ambientMap := inferInstance
  baseMap := b
  isPullback_emb := hb
  reindex := (IsPullbackSeq.exists_reindexing f hpb).choose
  levelMap := (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose
  reindex_lt := (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.1
  reindex_lt_succ := (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.2.1
  reindex_len := (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.2.2.1
  isPullback_level := (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.2.2.2.1
  isPullback_down := (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.1
  isPullback_step :=
    (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  comap_center_skipped :=
    (IsPullbackSeq.exists_reindexing f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end Hironaka

end
