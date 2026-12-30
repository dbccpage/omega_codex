import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.PruneCompare
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem imageIdeal_top_eq_top {S X : Scheme.{u}} (σ : S ⟶ X) :
    imageIdeal σ (⊤ : S.IdealSheafData) = ⊤ := by
  have hemp : IsEmpty ↥(⊤ : S.IdealSheafData).subscheme := inferInstance
  have hqc : QuasiCompact ((⊤ : S.IdealSheafData).subschemeι ≫ σ) := by
    constructor
    intro U _ _
    convert isCompact_empty
    exact Set.eq_empty_of_isEmpty _
  rw [imageIdeal_eq, ← Scheme.IdealSheafData.support_eq_bot_iff]
  have hs := Scheme.Hom.support_ker ((⊤ : S.IdealSheafData).subschemeι ≫ σ)
  rw [Set.range_eq_empty, closure_empty] at hs
  refine SetLike.coe_injective ?_
  rw [hs]
  simp

private theorem imageIdeal_eq_top_iff {S X : Scheme.{u}} (σ : S ⟶ X) [IsClosedImmersion σ]
    (I : S.IdealSheafData) : imageIdeal σ I = ⊤ ↔ I = ⊤ := by
  constructor
  · intro hI
    have h2 : (imageIdeal σ I).comap σ = I := comap_markedImageIdeal σ I
    rw [hI] at h2
    rw [← h2]
    simp
  · rintro rfl
    exact imageIdeal_top_eq_top σ

private theorem eqToHom_structMap {Sc : Scheme.{u}} (t : BlowupSeq Sc) {a a' : ℕ} (ha : a = a') :
    eqToHom (congrArg t.obj ha) ≫ t.structMap a' = t.structMap a := by
  subst ha
  simp

private theorem square_transport {Sc A C : Scheme.{u}} (t : BlowupSeq Sc) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.obj b) (f : A ⟶ t.obj a) (u : C ⟶ A)
    (H : g ≫ t.down hab = u ≫ f) :
    (g ≫ eqToHom (congrArg t.obj hb)) ≫ t.down hab'
      = u ≫ (f ≫ eqToHom (congrArg t.obj ha)) := by
  subst ha
  subst hb
  simpa using H

private theorem isClosedImmersion_comp_eqToHom {Sc A : Scheme.{u}} (t : BlowupSeq Sc) {a a' : ℕ}
    (ha : a = a') (f : A ⟶ t.obj a) (hf : IsClosedImmersion f) :
    IsClosedImmersion (f ≫ eqToHom (congrArg t.obj ha)) := by
  subst ha
  simpa using hf

private theorem center_eq_imageIdeal_comp_eqToHom {Sc A : Scheme.{u}} (t : BlowupSeq Sc)
    (I : A.IdealSheafData) {a a' : ℕ} (ha : a = a') (f : A ⟶ t.obj a)
    (hf : t.center a = imageIdeal f I) :
    t.center a' = imageIdeal (f ≫ eqToHom (congrArg t.obj ha)) I := by
  subst ha
  simpa using hf

private theorem ker_comp_eqToHom_eq_strictTransform {Sc A C : Scheme.{u}} (t : BlowupSeq Sc)
    {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b')
    (g : C ⟶ t.obj b) (f : A ⟶ t.obj a)
    (H : g.ker = strictTransform (t.down hab) (t.center a) f.ker) :
    (g ≫ eqToHom (congrArg t.obj hb)).ker
      = strictTransform (t.down hab') (t.center a') (f ≫ eqToHom (congrArg t.obj ha)).ker := by
  subst ha
  subst hb
  simpa using H

theorem isPushforwardSeq_prune {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : BlowupSeq S) (t : BlowupSeq X)
    (hN : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.obj i))
    (h : IsPushforwardSeq j B t) :
    IsPushforwardSeq j B.prune t.prune := by
  obtain ⟨hlen, σ, hci, h0, hsq, descentField1, hker⟩ := h
  have htriv : ∀ i : ℕ, i < B.length → (B.center i = ⊤ ↔ t.center i = ⊤) := by
    intro i hi
    have := hci i hi.le
    rw [descentField1 i hi]
    exact (imageIdeal_eq_top_iff (σ i hi.le) (B.center i)).symm
  have hretf : B.retained = t.retained :=
    BlowupSeq.retained_congr_of_center_top_iff B t hlen htriv
  have hplen : B.prunedLength = t.prunedLength :=
    BlowupSeq.prunedLength_congr_of_center_top_iff B t hlen htriv
  have hret : ∀ i : ℕ, B.retained i = t.retained i := fun i => congrFun hretf i
  have hdown : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.length),
      σ b hb ≫ t.down hab = B.down hab ≫ σ a (le_trans hab hb) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
        intro hb
        rw [t.down_self, B.down_self, Category.comp_id, Category.id_comp]
    | succ b hab ih =>
        intro hb
        have hbl : b < B.length := hb
        have e1 : t.blowupMap b ≫ t.down hab = t.down (le_trans hab (Nat.le_succ b)) := by
          rw [BlowupSeq.blowupMap_eq_down]
          exact t.down_trans hab (Nat.le_succ b)
        have e2 : B.blowupMap b ≫ B.down hab = B.down (le_trans hab (Nat.le_succ b)) := by
          rw [BlowupSeq.blowupMap_eq_down]
          exact B.down_trans hab (Nat.le_succ b)
        rw [← e1, ← Category.assoc, hsq b hbl, Category.assoc, ih hbl.le, ← Category.assoc, e2]
  have hstruct : ∀ (i : ℕ) (hi : i ≤ B.length),
      σ i hi ≫ t.structMap i = B.structMap i ≫ j := by
    intro i hi
    have hd := hdown 0 i (Nat.zero_le i) hi
    rw [BlowupSeq.structMap_def, BlowupSeq.structMap_def, ← Category.assoc (σ i hi), hd]
    simp only [Category.assoc, h0]
  have key : ∀ (a c : ℕ) (hac : a + 1 ≤ c), (∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤) →
      ∀ (hc : c ≤ B.length) (ha : a < B.length),
      (σ c hc).ker
        = strictTransform (t.down (Nat.le_of_succ_le hac)) (t.center a) (σ a ha.le).ker := by
    intro a c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ hc ha
        have hk := hker a ha
        rw [BlowupSeq.blowupMap_eq_down] at hk
        exact hk
    | succ c hac ih =>
        intro htop hc ha
        have hcl : c < B.length := hc
        have hc' : c ≤ B.length := le_of_lt hcl
        have htopc : ∀ d : ℕ, a + 1 ≤ d → d < c → t.center d = ⊤ :=
          fun d hd1 hd2 => htop d hd1 (Nat.lt_succ_of_lt hd2)
        have hctop : t.center c = ⊤ := htop c hac (Nat.lt_succ_self c)
        have : IsLocallyNoetherian (t.obj c) := hN c (by omega)
        have : IsLocallyNoetherian (t.obj (c + 1)) := hN (c + 1) (by omega)
        have ihc := ih htopc hc' ha
        have hk := hker c hcl
        rw [hctop, strictTransform_top_center (t.blowupMap c) ((σ c hcl.le).ker), ihc] at hk
        have hiso : IsIso (t.blowupMap c) := by
          have hB := t.isBlowup_blowupMap c (by omega)
          rw [hctop] at hB
          exact hB.isIso_top
        have hbl : IsBlowup (t.down (Nat.le_of_succ_le hac)) (t.center a) := by
          have : IsIso (t.down hac) := t.isIso_down_of_center_eq_top hac (by omega) htopc
          have hB : IsBlowup (t.blowupMap a) (t.center a) := t.isBlowup_blowupMap a (by omega)
          have hcomp := hB.comp_iso (asIso (t.down hac))
          have heq2 : (asIso (t.down hac)).hom ≫ t.blowupMap a
              = t.down (Nat.le_of_succ_le hac) := by
            rw [BlowupSeq.blowupMap_eq_down]
            exact t.down_trans (Nat.le_succ a) hac
          rw [heq2] at hcomp
          exact hcomp
        have heq : t.blowupMap c ≫ t.down (Nat.le_of_succ_le hac)
            = t.down (Nat.le_of_succ_le (le_trans hac (Nat.le_succ c))) := by
          rw [BlowupSeq.blowupMap_eq_down]
          exact t.down_trans (Nat.le_of_succ_le hac) (Nat.le_succ c)
        rw [hk, ← strictTransform_comp_isIso (t.blowupMap c) (t.down (Nat.le_of_succ_le hac))
          (t.center a) ((σ a ha.le).ker) hbl, heq]
  have h1 : ∀ (i : ℕ) (hi : i ≤ B.prunedLength),
      IsClosedImmersion (σ (B.retained i) (B.retained_le_length hi) ≫
        eqToHom (congrArg t.obj (hret i))) := by
    intro i hi
    exact isClosedImmersion_comp_eqToHom t (hret i) _ (hci _ _)
  have h2 : (σ (B.retained 0) (B.retained_le_length (Nat.zero_le B.prunedLength)) ≫
      eqToHom (congrArg t.obj (hret 0))) ≫ t.prune.isoZero.hom
      = B.prune.isoZero.hom ≫ j := by
    simp only [BlowupSeq.prune_isoZero, BlowupSeq.prunedIsoZero_hom]
    rw [Category.assoc, eqToHom_structMap t (hret 0)]
    exact hstruct (B.retained 0) (B.retained_le_length (Nat.zero_le B.prunedLength))
  have h3 : ∀ (i : ℕ) (hi : i < B.prunedLength),
      (σ (B.retained (i + 1)) (B.retained_le_length hi) ≫
          eqToHom (congrArg t.obj (hret (i + 1)))) ≫ t.prune.blowupMap i
        = B.prune.blowupMap i ≫
          (σ (B.retained i) (B.retained_le_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.obj (hret i))) := by
    intro i hi
    simp only [BlowupSeq.prune_blowupMap]
    exact square_transport t (hret i) (hret (i + 1))
      (B.retained_monotone (Nat.le_succ i) : B.retained i ≤ B.retained (i + 1))
      (t.retained_monotone (Nat.le_succ i) : t.retained i ≤ t.retained (i + 1)) _ _ _
      (hdown (B.retained i) (B.retained (i + 1))
        (B.retained_monotone (Nat.le_succ i) : B.retained i ≤ B.retained (i + 1))
        (B.retained_le_length hi))
  have h4 : ∀ (i : ℕ) (hi : i < B.prunedLength),
      t.prune.center i = imageIdeal (σ (B.retained i) (B.retained_le_length (le_of_lt hi)) ≫
        eqToHom (congrArg t.obj (hret i))) (B.prune.center i) := by
    intro i hi
    simp only [BlowupSeq.prune_center]
    exact center_eq_imageIdeal_comp_eqToHom t (B.center (B.retained i)) (hret i) _
      (descentField1 (B.retained i) (B.retained_lt_length hi))
  have h5 : ∀ (i : ℕ) (hi : i < B.prunedLength),
      (σ (B.retained (i + 1)) (B.retained_le_length hi) ≫
          eqToHom (congrArg t.obj (hret (i + 1)))).ker
        = strictTransform (t.prune.blowupMap i) (t.prune.center i)
          (σ (B.retained i) (B.retained_le_length (le_of_lt hi)) ≫
            eqToHom (congrArg t.obj (hret i))).ker := by
    intro i hi
    have htopd : ∀ d : ℕ, B.retained i + 1 ≤ d → d < B.retained (i + 1) → t.center d = ⊤ := by
      intro d hd1 hd2
      have hdlt : d < B.length := lt_of_lt_of_le hd2 (B.retained_le_length hi)
      exact (htriv d hdlt).1 (B.center_eq_top_of_retained_lt (Nat.lt_of_succ_le hd1) hd2)
    simp only [BlowupSeq.prune_blowupMap, BlowupSeq.prune_center]
    exact ker_comp_eqToHom_eq_strictTransform t (hret i) (hret (i + 1))
      (B.retained_monotone (Nat.le_succ i))
      (t.retained_monotone (Nat.le_succ i)) _ _
      (key (B.retained i) (B.retained (i + 1)) (B.succ_le_retained_succ i) htopd
        (B.retained_le_length hi) (B.retained_lt_length hi))
  exact ⟨hplen, fun i hi => σ (B.retained i) (B.retained_le_length hi) ≫
    eqToHom (congrArg t.obj (hret i)), h1, h2, h3, h4, h5⟩

end Hironaka
