import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.StrictTransformClosedImmersion
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartBlowup
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartTowers
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def subschemeIsoOfEq {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem subschemeIsoOfEq_hom_subschemeι {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (subschemeIsoOfEq h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [subschemeIsoOfEq]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

structure ChartPushforward (S S' : ChartSetup k Y pY) where
  ambientMap : S.ambient ⟶ S'.ambient
  isClosedImmersion_ambientMap : AlgebraicGeometry.IsClosedImmersion ambientMap
  emb_ambientMap : S.emb ≫ ambientMap = S'.emb
  len_eq : S.len = S'.len
  levelMap : ∀ i : ℕ, i ≤ S'.len → (S.level i ⟶ S'.level i)
  isClosedImmersion_levelMap :
    ∀ (i : ℕ) (hi : i ≤ S'.len), AlgebraicGeometry.IsClosedImmersion (levelMap i hi)
  levelMap_zero :
    levelMap 0 (Nat.zero_le _) ≫ S'.ambientSeq.isoZero.hom =
      S.ambientSeq.isoZero.hom ≫ ambientMap
  levelMap_blowdown :
    ∀ (i : ℕ) (hi : i < S'.len),
      levelMap (i + 1) hi ≫ S'.blowdown i = S.blowdown i ≫ levelMap i hi.le
  ambientCenter_eq :
    ∀ (i : ℕ) (hi : i < S'.len),
      S'.ambientCenter i = imageIdeal (levelMap i hi.le) (S.ambientCenter i)
  ker_levelMap_succ :
    ∀ (i : ℕ) (hi : i < S'.len),
      (levelMap (i + 1) hi).ker =
        strictTransform (S'.blowdown i) (S'.ambientCenter i) (levelMap i hi.le).ker

namespace ChartPushforward

section Basic

variable {S S' : ChartSetup k Y pY}

instance instIsClosedImmersionAmbientMap (P : ChartPushforward S S') :
    AlgebraicGeometry.IsClosedImmersion P.ambientMap :=
  P.isClosedImmersion_ambientMap

instance instIsClosedImmersionLevelMap (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.len) :
    AlgebraicGeometry.IsClosedImmersion (P.levelMap i hi) :=
  P.isClosedImmersion_levelMap i hi

theorem le_len (P : ChartPushforward S S') {i : ℕ} (hi : i ≤ S'.len) : i ≤ S.len :=
  hi.trans_eq P.len_eq.symm

end Basic

section OfSeq

variable (S S' : ChartSetup k Y pY) (f : S.ambient ⟶ S'.ambient)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem ofSeq_isClosedImmersion
    (h : IsPushforwardSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i ≤ S'.len) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem ofSeq_levelMap_zero
    (h : IsPushforwardSeq f S.ambientSeq S'.ambientSeq) :
    h.2.choose 0 ((Nat.zero_le S'.len).trans_eq h.1.symm) ≫ S'.ambientSeq.isoZero.hom =
      S.ambientSeq.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem ofSeq_levelMap_blowdown
    (h : IsPushforwardSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.len) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.blowdown i =
      S.blowdown i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem ofSeq_ambientCenter
    (h : IsPushforwardSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.len) :
    S'.ambientCenter i =
      imageIdeal (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.ambientCenter i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem ofSeq_ker
    (h : IsPushforwardSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.len) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      strictTransform (S'.blowdown i) (S'.ambientCenter i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def ofIsPushforwardSeq (hemb : S.emb ≫ f = S'.emb)
    (h : IsPushforwardSeq f S.ambientSeq S'.ambientSeq) : ChartPushforward S S' where
  ambientMap := f
  isClosedImmersion_ambientMap := inferInstance
  emb_ambientMap := hemb
  len_eq := h.1
  levelMap := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  isClosedImmersion_levelMap := fun i hi => ofSeq_isClosedImmersion S S' f h i hi
  levelMap_zero := ofSeq_levelMap_zero S S' f h
  levelMap_blowdown := fun i hi => ofSeq_levelMap_blowdown S S' f h i hi
  ambientCenter_eq := fun i hi => ofSeq_ambientCenter S S' f h i hi
  ker_levelMap_succ := fun i hi => ofSeq_ker S S' f h i hi

theorem ofIsPushforwardSeq_ambientMap (hemb : S.emb ≫ f = S'.emb)
    (h : IsPushforwardSeq f S.ambientSeq S'.ambientSeq) :
    (ofIsPushforwardSeq S S' f hemb h).ambientMap = f := rfl

end OfSeq

section Alive

variable {S S' : ChartSetup k Y pY}

private theorem map_aliveIdeal_levelMap {T T' : ChartSetup k Y pY}
    (P : ChartPushforward T T') (i : ℕ) :
    ∀ hi : i ≤ T'.len, (T.resolutionDef11 i).map (P.levelMap i hi) = T'.resolutionDef11 i := by
  induction i with
  | zero =>
    intro hi
    have key : T.ambientSeq.isoZero.inv ≫ P.levelMap 0 hi
        = P.ambientMap ≫ T'.ambientSeq.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.levelMap_zero, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.ambientSeq.isoZero.inv) ≫ P.levelMap 0 hi
        = T'.emb ≫ T'.ambientSeq.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.emb_ambientMap]
    rw [ChartSetup.aliveIdeal_zero, ChartSetup.aliveIdeal_zero, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.len := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.level (n + 1)) :=
      T.isNoetherian_level (n + 1) (P.le_len hi)
    have : AlgebraicGeometry.IsNoetherian (T'.level (n + 1)) :=
      T'.isNoetherian_level (n + 1) hi
    have hsq : P.levelMap (n + 1) hi ≫ T'.blowdown n = T.blowdown n ≫ P.levelMap n hn.le :=
      P.levelMap_blowdown n hn
    have hcenter : (T.ambientCenter n).map (P.levelMap n hn.le) = T'.ambientCenter n := by
      rw [map_eq_ker_subschemeι_comp, P.ambientCenter_eq n hn, imageIdeal_eq]
    have hker : Scheme.Hom.ker (P.levelMap (n + 1) hi)
        = strictTransform (T'.blowdown n) ((T.ambientCenter n).map (P.levelMap n hn.le))
            (Scheme.Hom.ker (P.levelMap n hn.le)) := by
      rw [hcenter]
      exact P.ker_levelMap_succ n hn
    have hmain := map_strictTransform_eq_strictTransform_map (P.levelMap n hn.le)
      (T.ambientCenter n) (T.resolutionDef11 n) (T.blowdown n) (T'.blowdown n)
      (P.levelMap (n + 1) hi) hsq hker
    rw [ChartSetup.aliveIdeal_succ, ChartSetup.aliveIdeal_succ, hmain, ih hn.le, hcenter]

theorem exists_aliveIso (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.len) :
    ∃ e : S.resolutionDef17 i ≅ S'.resolutionDef17 i,
      e.hom ≫ S'.resolutionDef21 i = S.resolutionDef21 i ≫ P.levelMap i hi := by
  have hmap := map_aliveIdeal_levelMap P i hi
  have hA : Scheme.Hom.ker (S.resolutionDef21 i) = S.resolutionDef11 i := by
    rw [S.aliveι_def]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.resolutionDef21 i) = S'.resolutionDef11 i := by
    rw [S'.aliveι_def]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.resolutionDef21 i ≫ P.levelMap i hi) := inferInstance
  have hker : Scheme.Hom.ker (S'.resolutionDef21 i) = Scheme.Hom.ker (S.resolutionDef21 i ≫ P.levelMap i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', hmap]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.resolutionDef21 i)
    (S.resolutionDef21 i ≫ P.levelMap i hi) hker
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.resolutionDef21 i)
    (S.resolutionDef21 i ≫ P.levelMap i hi) (le_of_eq hker)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def descentDef4 (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.len) :
    S.resolutionDef17 i ≅ S'.resolutionDef17 i :=
  (P.exists_aliveIso i hi).choose

@[reassoc (attr := simp)]
theorem aliveIso_hom_aliveι (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.len) :
    (P.descentDef4 i hi).hom ≫ S'.resolutionDef21 i = S.resolutionDef21 i ≫ P.levelMap i hi :=
  (P.exists_aliveIso i hi).choose_spec

@[reassoc]
theorem aliveIso_hom_aliveMap (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    (P.descentDef4 (i + 1) hi).hom ≫ S'.resolutionDef14 i =
      S.resolutionDef14 i ≫ (P.descentDef4 i hi.le).hom := by
  have hmono : Mono (S'.resolutionDef21 i) := by
    rw [ChartSetup.aliveι_def]
    infer_instance
  rw [← cancel_mono (S'.resolutionDef21 i)]
  simp only [Category.assoc]
  rw [aliveIso_hom_aliveι P i hi.le, ChartSetup.aliveMap_comp S' i, ← Category.assoc,
    aliveIso_hom_aliveι P (i + 1) hi, Category.assoc, P.levelMap_blowdown i hi,
    ← Category.assoc, ← ChartSetup.aliveMap_comp S i, Category.assoc]

theorem aliveIso_zero_hom_aliveIsoZero (P : ChartPushforward S S') :
    (P.descentDef4 0 (Nat.zero_le _)).hom ≫ S'.resolutionDef12.hom = S.resolutionDef12.hom := by
  have key : ((P.descentDef4 0 (Nat.zero_le _)).hom ≫ S'.resolutionDef12.hom) ≫ S'.emb
      = S.resolutionDef12.hom ≫ S'.emb := by
    calc ((P.descentDef4 0 (Nat.zero_le _)).hom ≫ S'.resolutionDef12.hom) ≫ S'.emb
        = (P.descentDef4 0 (Nat.zero_le _)).hom ≫ (S'.resolutionDef12.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.descentDef4 0 (Nat.zero_le _)).hom ≫ (S'.resolutionDef21 0 ≫ S'.ambientSeq.isoZero.hom) := by
          rw [S'.aliveIsoZero_hom_emb]
      _ = ((P.descentDef4 0 (Nat.zero_le _)).hom ≫ S'.resolutionDef21 0) ≫ S'.ambientSeq.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.resolutionDef21 0 ≫ P.levelMap 0 (Nat.zero_le _)) ≫ S'.ambientSeq.isoZero.hom := by
          rw [P.aliveIso_hom_aliveι 0 (Nat.zero_le _)]
      _ = S.resolutionDef21 0 ≫ (P.levelMap 0 (Nat.zero_le _) ≫ S'.ambientSeq.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.resolutionDef21 0 ≫ (S.ambientSeq.isoZero.hom ≫ P.ambientMap) := by
          rw [P.levelMap_zero]
      _ = (S.resolutionDef21 0 ≫ S.ambientSeq.isoZero.hom) ≫ P.ambientMap := by
          rw [Category.assoc]
      _ = (S.resolutionDef12.hom ≫ S.emb) ≫ P.ambientMap := by
          rw [S.aliveIsoZero_hom_emb]
      _ = S.resolutionDef12.hom ≫ (S.emb ≫ P.ambientMap) := by
          rw [Category.assoc]
      _ = S.resolutionDef12.hom ≫ S'.emb := by
          rw [P.emb_ambientMap]
  exact (cancel_mono S'.emb).mp key

private theorem range_subset_range_of_ker_le {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem support_ker_eq_range {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have hker : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (range_subset_range_of_ker_le _ h (le_of_eq hker.symm))
    (range_subset_range_of_ker_le h _ (le_of_eq hker))

theorem support_ambientCenter_eq_image (P : ChartPushforward S S') (i : ℕ) (hi : i < S'.len) :
    ((S'.ambientCenter i).support : Set ↥(S'.level i)) =
      ⇑(P.levelMap i hi.le) '' ((S.ambientCenter i).support : Set ↥(S.level i)) := by
  have hJ := P.ambientCenter_eq i hi
  rw [imageIdeal_eq] at hJ
  have hI : ((S.ambientCenter i).support : Set ↥(S.level i))
      = Set.range ⇑((S.ambientCenter i).subschemeι) := by
    have h2 := support_ker_eq_range ((S.ambientCenter i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.ambientCenter i).subschemeι ≫ P.levelMap i hi.le)
      = ⇑(P.levelMap i hi.le) ∘ ⇑((S.ambientCenter i).subschemeι) := rfl
  rw [hJ, support_ker_eq_range, hI, hcomp, Set.range_comp]

end Alive

end ChartPushforward

end Hironaka

end
