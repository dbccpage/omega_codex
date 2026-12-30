import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCoprod
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.ChartExtract
import Gln.AlgebraicGeometry.Resolution.Resolution.Extract
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

namespace ChartSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

instance instIsClosedImmersionEmbCompIsoZeroInv (S : ChartSetup k Y pY) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.ambientSeq.isoZero.inv) :=
  inferInstance

def frozenInto (T : ChartSetup k Y pY) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.frozenScheme s ⟶ T.frozenTotal i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.frozenScheme hs) ≫
          (coprod.inr : T.frozenScheme i ⟶ T.frozenTotal i ⨿ T.frozenScheme i)
      else
        frozenInto T s i (by omega) ≫
          (coprod.inl : T.frozenTotal i ⟶ T.frozenTotal i ⨿ T.frozenScheme i)

variable (S : ChartSetup k Y pY)

def resolutionDef10 {a b : ℕ} (h : a ≤ b) : S.resolutionDef17 b ⟶ S.resolutionDef17 a :=
  Nat.leRec (motive := fun n _ => S.resolutionDef17 n ⟶ S.resolutionDef17 a)
    (𝟙 (S.resolutionDef17 a)) (fun n _ f => S.resolutionDef14 n ≫ f) h

@[simp] theorem aliveDown_self (a : ℕ) :
    S.resolutionDef10 (le_refl a) = 𝟙 (S.resolutionDef17 a) := by
  exact Nat.leRec_self ..

private theorem aliveDown_succ_of_le (T : ChartSetup k Y pY) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.resolutionDef10 h' = T.resolutionDef14 b ≫ T.resolutionDef10 h := by
  exact Nat.leRec_succ ..

theorem aliveDown_aliveι {a b : ℕ} (h : a ≤ b) :
    S.resolutionDef10 h ≫ S.resolutionDef21 a = S.resolutionDef21 b ≫ S.ambientSeq.down h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.resolutionDef10 (Nat.le_refl a) = 𝟙 (S.resolutionDef17 a) := by
        simp [ChartSetup.resolutionDef10, Nat.leRec_self]
      have e2 : S.ambientSeq.down (Nat.le_refl a) = 𝟙 (S.ambientSeq.obj a) := by
        simp [BlowupSeq.down_def]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.resolutionDef10 (Nat.le_succ_of_le hb) = S.resolutionDef14 b ≫ S.resolutionDef10 hb :=
        aliveDown_succ_of_le S hb
      have e2 : S.ambientSeq.down (Nat.le_succ_of_le hb)
          = S.ambientSeq.blowupMap b ≫ S.ambientSeq.down hb := by
        rw [BlowupSeq.blowupMap_eq_down]
        exact (BlowupSeq.down_trans S.ambientSeq hb (Nat.le_succ b)).symm
      have e3 : S.resolutionDef14 b ≫ S.resolutionDef21 b
          = S.resolutionDef21 (b + 1) ≫ S.ambientSeq.blowupMap b := S.aliveMap_comp b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, e3]
      simp only [Category.assoc]

theorem aliveDown_succ {a b : ℕ} (h : a ≤ b) :
    S.resolutionDef10 (h.trans (Nat.le_succ b)) = S.resolutionDef14 b ≫ S.resolutionDef10 h := by
  simp [resolutionDef10, Nat.leRec_succ, h]

theorem aliveDown_trans {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.resolutionDef10 hbc ≫ S.resolutionDef10 hab = S.resolutionDef10 (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.resolutionDef17 b ⟶ S.resolutionDef17 b => f ≫ S.resolutionDef10 hab)
        (S.aliveDown_self b)).trans (Category.id_comp _)
  | succ n hbn ih =>
      rw [aliveDown_succ_of_le S hbn, aliveDown_succ_of_le S (hab.trans hbn),
        Category.assoc, ih]

private theorem exists_iso_coprod_of_isInitial {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem exists_iso_of_coprodIso_of_isInitial {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := exists_iso_coprod_of_isInitial (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem comp_inv_comp_hom_cancel {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem exists_aliveIsoZero :
    ∃ e : S.resolutionDef17 0 ≅ Y, e.hom ≫ S.emb = S.resolutionDef21 0 ≫ S.ambientSeq.isoZero.hom := by
  obtain ⟨e, he⟩ := exists_iso_of_coprodIso_of_isInitial (A := S.resolutionDef17 0)
    (B := S.frozenTotal 0) (Z := Y) initialIsInitial S.totalIsoZero
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom ≫
          (S.emb ≫ S.ambientSeq.isoZero.inv)) ≫ S.ambientSeq.isoZero.hom :=
        (comp_inv_comp_hom_cancel (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0)
          S.totalIsoZero.hom S.emb S.ambientSeq.isoZero).symm
    _ = S.resolutionDef21 0 ≫ S.ambientSeq.isoZero.hom :=
        congrArg (fun t => t ≫ S.ambientSeq.isoZero.hom) S.totalIsoZero_spec

def resolutionDef12 : S.resolutionDef17 0 ≅ Y := S.exists_aliveIsoZero.choose

theorem aliveIsoZero_hom_emb :
    S.resolutionDef12.hom ≫ S.emb = S.resolutionDef21 0 ≫ S.ambientSeq.isoZero.hom :=
  S.exists_aliveIsoZero.choose_spec

theorem aliveIsoZero_inv_aliveι :
    S.resolutionDef12.inv ≫ S.resolutionDef21 0 = S.emb ≫ S.ambientSeq.isoZero.inv := by
  have h : S.resolutionDef12.hom ≫ S.emb = S.resolutionDef21 0 ≫ S.ambientSeq.isoZero.hom :=
    S.aliveIsoZero_hom_emb
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem totalIsoZero_inv_eq :
    S.totalIsoZero.inv =
      S.resolutionDef12.inv ≫ (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) := by
  have h2 : S.resolutionDef12.hom ≫ (S.emb ≫ S.ambientSeq.isoZero.inv) = S.resolutionDef21 0 := by
    rw [← Category.assoc, S.aliveIsoZero_hom_emb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom =
      S.resolutionDef12.hom := by
    refine (cancel_mono (S.emb ≫ S.ambientSeq.isoZero.inv)).mp ?_
    rw [Category.assoc, S.totalIsoZero_spec, h2]
  refine (cancel_mono S.totalIsoZero.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem inl_totalIsoZero_hom :
    (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom =
      S.resolutionDef12.hom := by
  have h : S.resolutionDef12.hom ≫ S.totalIsoZero.inv =
      (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) := by
    rw [S.totalIsoZero_inv_eq, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def resolutionDef19 (i : ℕ) : S.resolutionDef17 i ⟶ Y :=
  S.resolutionDef10 (Nat.zero_le i) ≫ S.resolutionDef12.hom

theorem aliveStruct_emb (i : ℕ) :
    S.resolutionDef19 i ≫ S.emb = S.resolutionDef21 i ≫ S.ambientSeq.structMap i := by
  have h1 : S.resolutionDef19 i = S.resolutionDef10 (Nat.zero_le i) ≫ S.resolutionDef12.hom := rfl
  have h2 : S.ambientSeq.structMap i
      = S.ambientSeq.down (Nat.zero_le i) ≫ S.ambientSeq.isoZero.hom :=
    BlowupSeq.structMap_def S.ambientSeq i
  rw [h1, Category.assoc, S.aliveIsoZero_hom_emb, ← Category.assoc,
    S.aliveDown_aliveι (Nat.zero_le i), Category.assoc, h2]

theorem aliveStruct_zero : S.resolutionDef19 0 = S.resolutionDef12.hom := by
  have h : S.resolutionDef10 (Nat.zero_le 0) = 𝟙 (S.resolutionDef17 0) := S.aliveDown_self 0
  show S.resolutionDef10 (Nat.zero_le 0) ≫ S.resolutionDef12.hom = S.resolutionDef12.hom
  rw [h, Category.id_comp]

theorem aliveStruct_succ (i : ℕ) :
    S.resolutionDef19 (i + 1) = S.resolutionDef14 i ≫ S.resolutionDef19 i := by
  have h : S.resolutionDef10 (Nat.zero_le (i + 1)) = S.resolutionDef14 i ≫ S.resolutionDef10 (Nat.zero_le i) :=
    aliveDown_succ_of_le S (Nat.zero_le i)
  show S.resolutionDef10 (Nat.zero_le (i + 1)) ≫ S.resolutionDef12.hom
      = S.resolutionDef14 i ≫ (S.resolutionDef10 (Nat.zero_le i) ≫ S.resolutionDef12.hom)
  rw [h, Category.assoc]

theorem aliveDown_aliveStruct {a b : ℕ} (h : a ≤ b) :
    S.resolutionDef10 h ≫ S.resolutionDef19 a = S.resolutionDef19 b := by
  calc S.resolutionDef10 h ≫ S.resolutionDef19 a
      = (S.resolutionDef10 h ≫ S.resolutionDef10 (Nat.zero_le a)) ≫ S.resolutionDef12.hom :=
        (Category.assoc _ _ _).symm
    _ = S.resolutionDef10 (Nat.zero_le b) ≫ S.resolutionDef12.hom :=
        congrArg (fun t : S.resolutionDef17 b ⟶ S.resolutionDef17 0 => t ≫ S.resolutionDef12.hom)
          (S.aliveDown_trans (Nat.zero_le a) h)
    _ = S.resolutionDef19 b := rfl

def frozenTotalInl (i : ℕ) : S.frozenTotal i ⟶ S.frozenTotal (i + 1) :=
  (coprod.inl : S.frozenTotal i ⟶ S.frozenTotal i ⨿ S.frozenScheme i)

theorem frozenTotalInl_eq (i : ℕ) :
    S.frozenTotalInl i = (coprod.inl : S.frozenTotal i ⟶ S.frozenTotal i ⨿ S.frozenScheme i) :=
  rfl

theorem frozenTotalInl_inr_transition (i : ℕ) :
    S.frozenTotalInl i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.transition i =
      (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) :=
  S.transition_inr_inl i

theorem frozenTotalInl_inr_transition_assoc (i : ℕ) {T : Scheme.{u}}
    (g : S.totalSpace i ⟶ T) :
    S.frozenTotalInl i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.transition i ≫ g =
      (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) ≫ g := by
  have h : S.frozenTotalInl i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
      S.transition i = (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) :=
    S.frozenTotalInl_inr_transition i
  calc S.frozenTotalInl i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.transition i ≫ g
      = (S.frozenTotalInl i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
          S.transition i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) ≫ g := by rw [h]

def frozenTotalInr (i : ℕ) : S.frozenScheme i ⟶ S.frozenTotal (i + 1) :=
  (coprod.inr : S.frozenScheme i ⟶ S.frozenTotal i ⨿ S.frozenScheme i)

theorem frozenTotalInr_eq (i : ℕ) :
    S.frozenTotalInr i = (coprod.inr : S.frozenScheme i ⟶ S.frozenTotal i ⨿ S.frozenScheme i) :=
  rfl

theorem frozenTotalInr_inr_transition (i : ℕ) :
    S.frozenTotalInr i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.transition i =
      S.frozenι i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) :=
  S.transition_inr_inr i

theorem frozenTotalInr_inr_transition_assoc (i : ℕ) {T : Scheme.{u}}
    (g : S.totalSpace i ⟶ T) :
    S.frozenTotalInr i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.transition i ≫ g =
      S.frozenι i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ g := by
  have h : S.frozenTotalInr i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
      S.transition i = S.frozenι i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) :=
    S.frozenTotalInr_inr_transition i
  calc S.frozenTotalInr i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
        S.transition i ≫ g
      = (S.frozenTotalInr i ≫ (coprod.inr : S.frozenTotal (i + 1) ⟶ S.totalSpace (i + 1)) ≫
          S.transition i) ≫ g := by simp only [Category.assoc]
    _ = (S.frozenι i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i)) ≫ g := by rw [h]
    _ = S.frozenι i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ g :=
        Category.assoc _ _ _

theorem frozenTotal_succ_hom_ext (i : ℕ) {T : Scheme.{u}}
    {f g : S.frozenTotal (i + 1) ⟶ T}
    (hl : S.frozenTotalInl i ≫ f = S.frozenTotalInl i ≫ g)
    (hr : S.frozenTotalInr i ≫ f = S.frozenTotalInr i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem frozenInto_succ_of_lt (s i : ℕ) (h : s < i) :
    S.frozenInto s (i + 1) (Nat.lt_succ_of_lt h) = S.frozenInto s i h ≫ S.frozenTotalInl i := by
  have hne : ¬ (s = i) := by omega
  exact dif_neg hne

theorem frozenInto_self (i : ℕ) :
    S.frozenInto i (i + 1) (Nat.lt_succ_self i) = S.frozenTotalInr i := by
  rw [frozenInto]
  simp [frozenTotalInr_eq]

private theorem frozenTotal_hom_ext_forall (W : ChartSetup k Y pY) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.frozenTotal i ⟶ Z),
      (∀ s (hs : s < i), W.frozenInto s i hs ≫ f = W.frozenInto s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.frozenTotal 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.frozenTotal_succ_hom_ext i ?_ ?_
      · refine ih Z (W.frozenTotalInl i ≫ f) (W.frozenTotalInl i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.frozenInto_succ_of_lt s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.frozenInto_self i] at h
        exact h

theorem frozenTotal_hom_ext (i : ℕ) {T : Scheme.{u}} {f g : S.frozenTotal i ⟶ T}
    (hf : ∀ s (hs : s < i), S.frozenInto s i hs ≫ f = S.frozenInto s i hs ≫ g) : f = g :=
  frozenTotal_hom_ext_forall S i T f g hf

theorem inl_transition (i : ℕ) :
    (coprod.inl : S.resolutionDef17 (i + 1) ⟶ S.totalSpace (i + 1)) ≫ S.transition i =
      S.resolutionDef14 i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) :=
  S.transition_inl i

theorem inl_transition_assoc (i : ℕ) {T : Scheme.{u}} (g : S.totalSpace i ⟶ T) :
    (coprod.inl : S.resolutionDef17 (i + 1) ⟶ S.totalSpace (i + 1)) ≫ S.transition i ≫ g =
      S.resolutionDef14 i ≫ (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ g := by
  rw [← Category.assoc, S.transition_inl i, Category.assoc]

def totalDown {a b : ℕ} (h : a ≤ b) : S.totalSpace b ⟶ S.totalSpace a :=
  Nat.leRec (motive := fun n _ => S.totalSpace n ⟶ S.totalSpace a)
    (𝟙 (S.totalSpace a)) (fun n _ f => S.transition n ≫ f) h

@[simp] theorem totalDown_self (a : ℕ) :
    S.totalDown (le_refl a) = 𝟙 (S.totalSpace a) := by
  exact Nat.leRec_self ..

theorem totalDown_succ {a b : ℕ} (h : a ≤ b) :
    S.totalDown (h.trans (Nat.le_succ b)) = S.transition b ≫ S.totalDown h := by
  simp [totalDown, Nat.leRec_succ, h]

private theorem totalDown_succ_of_le (T : ChartSetup k Y pY) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.totalDown h' = T.transition b ≫ T.totalDown h := by
  exact Nat.leRec_succ ..

theorem totalDown_trans {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.totalDown hbc ≫ S.totalDown hab = S.totalDown (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.totalSpace b ⟶ S.totalSpace b => f ≫ S.totalDown hab)
        (S.totalDown_self b)).trans (Category.id_comp _)
  | succ n hbn ih =>
      rw [totalDown_succ_of_le S hbn, totalDown_succ_of_le S (hab.trans hbn),
        Category.assoc, ih]

theorem inl_totalDown {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.resolutionDef17 b ⟶ S.totalSpace b) ≫ S.totalDown h =
      S.resolutionDef10 h ≫ (coprod.inl : S.resolutionDef17 a ⟶ S.totalSpace a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.totalDown_self a, S.aliveDown_self a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [totalDown_succ_of_le S hb, aliveDown_succ_of_le S hb,
        ← Category.assoc, S.inl_transition b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem frozenInto_inr_totalDown_forall (W : ChartSetup k Y pY) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (has : a ≤ s) (hsb : s < b),
      W.frozenInto s b hsb ≫ (coprod.inr : W.frozenTotal b ⟶ W.totalSpace b) ≫ W.totalDown hab =
        W.frozenι s ≫ W.resolutionDef10 has ≫ (coprod.inl : W.resolutionDef17 a ⟶ W.totalSpace a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ hsb => absurd hsb (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab has hsb
      by_cases h : s = b
      · subst h
        have hd : W.totalDown hab = W.transition s ≫ W.totalDown has := W.totalDown_succ has
        have hfs : W.frozenInto s (s + 1) hsb = W.frozenTotalInr s := W.frozenInto_self s
        rw [hfs, hd, W.frozenTotalInr_inr_transition_assoc s (W.totalDown has),
          W.inl_totalDown has]
      · have hsb' : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp hsb) h
        have hab' : a ≤ b := has.trans hsb'.le
        have hd : W.totalDown hab = W.transition b ≫ W.totalDown hab' := W.totalDown_succ hab'
        have hf : W.frozenInto s (b + 1) hsb = W.frozenInto s b hsb' ≫ W.frozenTotalInl b :=
          W.frozenInto_succ_of_lt s b hsb'
        rw [hf, hd, Category.assoc,
          W.frozenTotalInl_inr_transition_assoc b (W.totalDown hab')]
        exact ih a s hab' has hsb'

theorem frozenInto_inr_totalDown {a b s : ℕ} (hab : a ≤ b) (has : a ≤ s) (hsb : s < b) :
    S.frozenInto s b hsb ≫ (coprod.inr : S.frozenTotal b ⟶ S.totalSpace b) ≫ S.totalDown hab =
      S.frozenι s ≫ S.resolutionDef10 has ≫ (coprod.inl : S.resolutionDef17 a ⟶ S.totalSpace a) :=
  frozenInto_inr_totalDown_forall S b a s hab has hsb

def frozenUp {a b : ℕ} (h : a ≤ b) : S.frozenTotal a ⟶ S.frozenTotal b :=
  Nat.leRec (motive := fun n _ => S.frozenTotal a ⟶ S.frozenTotal n)
    (𝟙 (S.frozenTotal a)) (fun n _ f => f ≫ S.frozenTotalInl n) h

@[simp] theorem frozenUp_self (a : ℕ) :
    S.frozenUp (le_refl a) = 𝟙 (S.frozenTotal a) := by
  exact Nat.leRec_self ..

theorem frozenUp_succ {a b : ℕ} (h : a ≤ b) :
    S.frozenUp (h.trans (Nat.le_succ b)) = S.frozenUp h ≫ S.frozenTotalInl b := by
  exact Nat.leRec_succ ..

private theorem frozenUp_succ_of_le (T : ChartSetup k Y pY) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.frozenUp h' = T.frozenUp h ≫ T.frozenTotalInl b := by
  exact Nat.leRec_succ ..

theorem frozenInto_frozenUp {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.frozenInto s a hsa ≫ S.frozenUp hab = S.frozenInto s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.frozenTotal a ⟶ S.frozenTotal a => S.frozenInto s a hsa ≫ t)
          (S.frozenUp_self a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.frozenUp (Nat.le_succ_of_le hb) = S.frozenUp hb ≫ S.frozenTotalInl b :=
        frozenUp_succ_of_le S hb
      calc S.frozenInto s a hsa ≫ S.frozenUp (Nat.le_succ_of_le hb)
          = S.frozenInto s a hsa ≫ (S.frozenUp hb ≫ S.frozenTotalInl b) :=
            congrArg
              (fun t : S.frozenTotal a ⟶ S.frozenTotal (b + 1) => S.frozenInto s a hsa ≫ t) h1
        _ = (S.frozenInto s a hsa ≫ S.frozenUp hb) ≫ S.frozenTotalInl b :=
            (Category.assoc _ _ _).symm
        _ = S.frozenInto s b (lt_of_lt_of_le hsa hb) ≫ S.frozenTotalInl b :=
            congrArg (fun t : S.frozenScheme s ⟶ S.frozenTotal b => t ≫ S.frozenTotalInl b) ih
        _ = S.frozenInto s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.frozenInto_succ_of_lt s b (lt_of_lt_of_le hsa hb)).symm

theorem frozenUp_inr_totalDown {a b : ℕ} (hab : a ≤ b) :
    S.frozenUp hab ≫ (coprod.inr : S.frozenTotal b ⟶ S.totalSpace b) ≫ S.totalDown hab =
      (coprod.inr : S.frozenTotal a ⟶ S.totalSpace a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.frozenUp_self a, S.totalDown_self a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [frozenUp_succ_of_le S hb, totalDown_succ_of_le S hb, Category.assoc,
        S.frozenTotalInl_inr_transition_assoc b (S.totalDown hb), ih]

theorem ambientCenterTrace_le_aliveCenter (i : ℕ) :
    S.ambientCenterTrace i ≤ S.resolutionDef9 i := by
  have h : S.resolutionDef9 i =
      ((S.ambientCenterTrace i).comap (S.frozenCompl i).ι).map (S.frozenCompl i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem hom_comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem support_aliveCenter_subset_preimage (i : ℕ) :
    ((S.resolutionDef9 i).support : Set ↥(S.resolutionDef17 i)) ⊆
      ⇑(S.resolutionDef21 i).base ⁻¹' ((S.ambientCenter i).support : Set ↥(S.level i)) := by
  have h1 : (S.ambientCenter i).comap (S.resolutionDef21 i) ≤ S.resolutionDef9 i :=
    S.ambientCenterTrace_le_aliveCenter i
  have h2 : S.ambientCenter i ≤ (S.resolutionDef9 i).map (S.resolutionDef21 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.resolutionDef9 i).subschemeMap (S.ambientCenter i) (S.resolutionDef21 i) h2 ≫
        (S.ambientCenter i).subschemeι =
      (S.resolutionDef9 i).subschemeι ≫ S.resolutionDef21 i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.resolutionDef9 i).subschemeMap (S.ambientCenter i) (S.resolutionDef21 i) h2 ≫
        (S.ambientCenter i).subschemeι).base z =
      ⇑((S.resolutionDef9 i).subschemeι ≫ S.resolutionDef21 i).base z := by
    rw [hu]
  rw [hom_comp_base_apply, hom_comp_base_apply] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end ChartSetup

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]

theorem chartRawSeq_blowupMap (S : ChartSetup k Y pY) (h : S.IsExtractionBlowup) (i : ℕ) :
    (S.rawSeq h).blowupMap i = S.transition i := by
  have h1 : (S.rawSeq h).blowupMap i = (S.rawSeq h).down (Nat.le_succ i) :=
    BlowupSeq.blowupMap_eq_down (S.rawSeq h) i
  have h2 : (S.rawSeq h).down (Nat.le_succ i)
      = (S.rawSeq h).tower.map (homOfLE (Nat.le_succ i)).op :=
    BlowupSeq.down_def (S.rawSeq h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.totalTower_map_succ i

theorem chartRawSeq_down (S : ChartSetup k Y pY) (h : S.IsExtractionBlowup) {a b : ℕ}
    (hab : a ≤ b) : (S.rawSeq h).down hab = S.totalDown hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.rawSeq h).down (Nat.le_refl a) = 𝟙 ((S.rawSeq h).tower.obj (op a)) :=
        (BlowupSeq.down_def (S.rawSeq h) (Nat.le_refl a)).trans
          ((S.rawSeq h).tower.map_id (op a))
      exact h1.trans (S.totalDown_self a).symm
  | succ b hb ih =>
      have e1 : (S.rawSeq h).down (hb.trans (Nat.le_succ b))
          = (S.rawSeq h).down (Nat.le_succ b) ≫ (S.rawSeq h).down hb :=
        (BlowupSeq.down_trans (S.rawSeq h) hb (Nat.le_succ b)).symm
      have e2 : (S.rawSeq h).down (Nat.le_succ b) = S.transition b :=
        (BlowupSeq.blowupMap_eq_down (S.rawSeq h) b).symm.trans (chartRawSeq_blowupMap S h b)
      have e3 : S.totalDown (hb.trans (Nat.le_succ b)) = S.transition b ≫ S.totalDown hb :=
        S.totalDown_succ hb
      have e4 : (S.rawSeq h).down (Nat.le_succ b) ≫ (S.rawSeq h).down hb
          = S.transition b ≫ S.totalDown hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans e4).trans e3.symm

theorem chartFrozenInto_inr_structMap (S : ChartSetup k Y pY) (h : S.IsExtractionBlowup)
    (s i : ℕ) (hs : s < i) :
    S.frozenInto s i hs ≫ (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) ≫
        (S.rawSeq h).structMap i =
      S.frozenι s ≫ S.resolutionDef19 s := by
  have hdown : (S.rawSeq h).down (Nat.zero_le i) = S.totalDown (Nat.zero_le i) :=
    chartRawSeq_down S h (Nat.zero_le i)
  have hstruct : (S.rawSeq h).structMap i
      = S.totalDown (Nat.zero_le i) ≫ S.totalIsoZero.hom :=
    Eq.trans (BlowupSeq.structMap_def (S.rawSeq h) i)
      (congrArg (fun t : S.totalSpace i ⟶ S.totalSpace 0 => t ≫ S.totalIsoZero.hom) hdown)
  have hkey := S.frozenInto_inr_totalDown (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.frozenInto s i hs ≫ (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) ≫
        (S.rawSeq h).structMap i
      = (S.frozenInto s i hs ≫ (coprod.inr : S.frozenTotal i ⟶ S.totalSpace i) ≫
          S.totalDown (Nat.zero_le i)) ≫ S.totalIsoZero.hom := by
        rw [hstruct]; simp only [Category.assoc]
    _ = (S.frozenι s ≫ S.resolutionDef10 (Nat.zero_le s) ≫
          (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0)) ≫ S.totalIsoZero.hom := by
        rw [hkey]
    _ = S.frozenι s ≫ S.resolutionDef10 (Nat.zero_le s) ≫
          ((coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom) := by
        simp only [Category.assoc]
    _ = S.frozenι s ≫ S.resolutionDef10 (Nat.zero_le s) ≫ S.resolutionDef12.hom := by
        rw [S.inl_totalIsoZero_hom]
    _ = S.frozenι s ≫ S.resolutionDef19 s := rfl

theorem chartRawSeq_inl_structMap (S : ChartSetup k Y pY) (h : S.IsExtractionBlowup) (i : ℕ) :
    (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ (S.rawSeq h).structMap i =
      S.resolutionDef19 i := by
  have hdown : (S.rawSeq h).down (Nat.zero_le i) = S.totalDown (Nat.zero_le i) :=
    chartRawSeq_down S h (Nat.zero_le i)
  have hstruct : (S.rawSeq h).structMap i
      = S.totalDown (Nat.zero_le i) ≫ S.totalIsoZero.hom :=
    Eq.trans (BlowupSeq.structMap_def (S.rawSeq h) i)
      (congrArg (fun t : S.totalSpace i ⟶ S.totalSpace 0 => t ≫ S.totalIsoZero.hom) hdown)
  calc (coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ (S.rawSeq h).structMap i
      = ((coprod.inl : S.resolutionDef17 i ⟶ S.totalSpace i) ≫ S.totalDown (Nat.zero_le i)) ≫
          S.totalIsoZero.hom := by
        rw [hstruct]; simp only [Category.assoc]
    _ = (S.resolutionDef10 (Nat.zero_le i) ≫ (coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0)) ≫
          S.totalIsoZero.hom := by
        rw [S.inl_totalDown (Nat.zero_le i)]
    _ = S.resolutionDef10 (Nat.zero_le i) ≫
          ((coprod.inl : S.resolutionDef17 0 ⟶ S.totalSpace 0) ≫ S.totalIsoZero.hom) :=
        Category.assoc _ _ _
    _ = S.resolutionDef10 (Nat.zero_le i) ≫ S.resolutionDef12.hom := by
        rw [S.inl_totalIsoZero_hom]
    _ = S.resolutionDef19 i := rfl

end Hironaka

end
