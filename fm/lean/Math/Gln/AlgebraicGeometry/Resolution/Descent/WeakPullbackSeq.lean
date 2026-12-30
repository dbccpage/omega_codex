import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.PruneBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace Hironaka

def IsWeakPullbackSeq {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSeq X')
    (s : BlowupSeq X) : Prop :=
  ∃ (r : ℕ → ℕ) (e : ∀ i, i ≤ s'.length → (s'.obj i ≅ pullback φ (s.structMap (r i)))),
    (∀ i < s'.length, r i < s.length) ∧
    (∀ i j : ℕ, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i < s.length, (¬ ∃ j < s'.length, r j = i) →
      ¬ ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structMap i))).support) ∧
    (∀ (i : ℕ) (hi : i ≤ s'.length),
      (e i hi).hom ≫ pullback.fst φ (s.structMap (r i)) = s'.structMap i) ∧
    (∀ (i : ℕ) (hi : i < s'.length) (hr : r i ≤ r (i + 1)),
      s'.blowupMap i ≫ (e i (Nat.le_of_lt hi)).hom =
        (e (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ s.pullbackMap φ hr) ∧
    (∀ (i : ℕ) (hi : i < s'.length),
      s'.center i =
        (s.center (r i)).comap
          ((e i (Nat.le_of_lt hi)).hom ≫ pullback.snd φ (s.structMap (r i))))

private theorem ne_top_iff_support_nonempty {X : Scheme.{u}} (I : X.IdealSheafData) :
    I ≠ ⊤ ↔ ∃ x, x ∈ I.support := by
  have hiff : I.support = ⊥ ↔ I = ⊤ := by simp
  constructor
  · intro hne
    by_contra hx
    refine hne (hiff.mp (SetLike.ext fun y => ⟨fun hy => ?_, fun hy => (hy : False).elim⟩))
    exact absurd (⟨y, hy⟩ : ∃ x, x ∈ I.support) hx
  · rintro ⟨x, hx⟩ hI
    rw [hiff.mpr hI] at hx
    exact hx

private theorem comap_iso_ne_top {X Y : Scheme.{u}} (E : X ≅ Y) (J : Y.IdealSheafData)
    (h : J ≠ ⊤) : J.comap E.hom ≠ ⊤ := by
  intro hc
  apply h
  have hJ : J = (J.comap E.hom).comap E.inv := by
    rw [← Scheme.IdealSheafData.comap_comp, E.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [hJ, hc, Scheme.IdealSheafData.comap_top]

private theorem comp_congr_right {A B C : Scheme.{u}} (u : A ⟶ B) {f g : B ⟶ C} (hfg : f = g)
    {k : A ⟶ C} (hk : u ≫ g = k) : u ≫ f = k := by
  rw [hfg]
  exact hk

private theorem comp_assoc_of {A B C D : Scheme.{u}} {u : A ⟶ B} {v : B ⟶ C} {w : A ⟶ C}
    (h : u ≫ v = w) (k : C ⟶ D) : u ≫ v ≫ k = w ≫ k := by
  rw [← Category.assoc, h]

private theorem comap_congr {A B : Scheme.{u}} {u v : A ⟶ B} (h : u = v) (I : B.IdealSheafData) :
    I.comap u = I.comap v := by
  rw [h]

private theorem comap_congr_ideal {A B : Scheme.{u}} (u : A ⟶ B) {I J : B.IdealSheafData}
    (h : I = J) : I.comap u = J.comap u := by
  rw [h]

private noncomputable def pbT {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ⟶ pullback φ g :=
  pullback.lift (pullback.fst φ f) (pullback.snd φ f ≫ θ.hom)
    (by rw [Category.assoc, hθ]; exact pullback.condition)

private theorem pbT_fst {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pbT φ f g θ hθ ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback.lift_fst _ _ _

private theorem pbT_snd {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pbT φ f g θ hθ ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback.lift_snd _ _ _

private noncomputable def pbIso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ≅ pullback φ g where
  hom := pbT φ f g θ hθ
  inv := pbT φ g f θ.symm (by rw [← hθ, Iso.symm_hom, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pbT_fst, pbT_fst, Category.id_comp]
    · rw [Category.assoc, pbT_snd, ← Category.assoc, pbT_snd, Category.assoc, Iso.symm_hom,
        θ.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pbT_fst, pbT_fst, Category.id_comp]
    · rw [Category.assoc, pbT_snd, ← Category.assoc, pbT_snd, Category.assoc, Iso.symm_hom,
        θ.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem pbIso_hom_fst {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pbIso φ f g θ hθ).hom ≫ pullback.fst φ g = pullback.fst φ f :=
  pbT_fst φ f g θ hθ

private theorem pbIso_hom_snd {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pbIso φ f g θ hθ).hom ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pbT_snd φ f g θ hθ

private theorem exists_iso_of_iso {X X' A Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (u : A ≅ pullback φ f) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    ∃ v : A ≅ pullback φ g,
      v.hom ≫ pullback.fst φ g = u.hom ≫ pullback.fst φ f ∧
      v.hom ≫ pullback.snd φ g = u.hom ≫ pullback.snd φ f ≫ θ.hom := by
  refine ⟨u ≪≫ pbIso φ f g θ hθ, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, pbIso_hom_fst]
  · rw [Iso.trans_hom, Category.assoc, pbIso_hom_snd]

private theorem descent_lemma14 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X)
    (g : Z' ⟶ X) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) (I : Z.IdealSheafData)
    (J : Z'.IdealSheafData) (hIJ : J.comap θ.hom = I) :
    (I.comap (pullback.snd φ f) ≠ ⊤) ↔ (J.comap (pullback.snd φ g) ≠ ⊤) := by
  have hkey : (J.comap (pullback.snd φ g)).comap (pbIso φ f g θ hθ).hom
      = I.comap (pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, pbIso_hom_snd, Scheme.IdealSheafData.comap_comp, hIJ]
  constructor
  · intro h hc
    apply h
    rw [← hkey, hc, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [← hkey]
    exact comap_iso_ne_top (pbIso φ f g θ hθ) _ h

private theorem prune_comap_ne_top_iff {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSeq X)
    (i : ℕ) :
    ((s.center (s.retained i)).comap (pullback.snd φ (s.structMap (s.retained i))) ≠ ⊤) ↔
      ((s.prune.center i).comap (pullback.snd φ (s.prune.structMap i)) ≠ ⊤) :=
  descent_lemma14 φ (s.structMap (s.retained i)) (s.prune.structMap i) (Iso.refl _)
    ((Category.id_comp (s.prune.structMap i)).trans (s.prune_structMap_eq i))
    (s.center (s.retained i)) (s.prune.center i) (Scheme.IdealSheafData.comap_id _)

private theorem structMap_eqToIso {X : Scheme.{u}} (s : BlowupSeq X) {a b : ℕ} (hab : a = b) :
    (eqToIso (congrArg s.obj hab)).hom ≫ s.structMap b = s.structMap a := by
  subst hab
  simp

private theorem center_comap_eqToIso {X : Scheme.{u}} (s : BlowupSeq X) {a b : ℕ} (hab : a = b) :
    (s.center b).comap (eqToIso (congrArg s.obj hab)).hom = s.center a := by
  subst hab
  simp

private theorem down_eqToIso {X : Scheme.{u}} (s : BlowupSeq X) {p q p' q' : ℕ}
    (hp : p = p') (hq : q = q') (hpq : p ≤ q) (hpq' : p' ≤ q') :
    s.down hpq ≫ (eqToIso (congrArg s.obj hp)).hom
      = (eqToIso (congrArg s.obj hq)).hom ≫ s.down hpq' := by
  subst hp
  subst hq
  simp

private theorem center_comap_ne_top_congr {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : BlowupSeq X)
    {a b : ℕ} (hab : a = b)
    (h : (s.center b).comap (pullback.snd φ (s.structMap b)) ≠ ⊤) :
    (s.center a).comap (pullback.snd φ (s.structMap a)) ≠ ⊤ := by
  subst hab
  exact h

private theorem pullbackMap_self {X X' : Scheme.{u}} (s : BlowupSeq X) (φ : X' ⟶ X) {i : ℕ}
    (h : i ≤ i) : s.pullbackMap φ h = 𝟙 (pullback φ (s.structMap i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.pullbackMap_fst, Category.id_comp]
  · rw [s.pullbackMap_snd, s.down_self, Category.comp_id, Category.id_comp]

private theorem pullbackMap_comp {X X' : Scheme.{u}} (s : BlowupSeq X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    s.pullbackMap φ hbc ≫ s.pullbackMap φ hab = s.pullbackMap φ (hab.trans hbc) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.pullbackMap_fst, s.pullbackMap_fst, s.pullbackMap_fst]
  · rw [Category.assoc, s.pullbackMap_snd, ← Category.assoc, s.pullbackMap_snd, Category.assoc,
      s.down_trans, s.pullbackMap_snd]

private theorem pullbackMap_comp_assoc {X X' : Scheme.{u}} (s : BlowupSeq X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {W : Scheme.{u}}
    (k : pullback φ (s.structMap a) ⟶ W) :
    s.pullbackMap φ hbc ≫ s.pullbackMap φ hab ≫ k
      = s.pullbackMap φ (hab.trans hbc) ≫ k := by
  rw [← Category.assoc, pullbackMap_comp]

private theorem pullbackMap_snd_assoc {X X' : Scheme.{u}} (s : BlowupSeq X) (φ : X' ⟶ X)
    {i i' : ℕ} (h : i ≤ i') {W : Scheme.{u}} (k : s.obj i ⟶ W) :
    s.pullbackMap φ h ≫ pullback.snd φ (s.structMap i) ≫ k
      = pullback.snd φ (s.structMap i') ≫ s.down h ≫ k := by
  rw [← Category.assoc, s.pullbackMap_snd, Category.assoc]

namespace IsWeakPullbackSeq

theorem prune_isPullbackSeq {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSeq X'}
    {s : BlowupSeq X} (h : IsWeakPullbackSeq φ s' s) :
    IsPullbackSeq φ s'.prune s.prune := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hle : ∀ j : ℕ, j ≤ s'.prunedLength → s'.retained j ≤ s'.length := fun j hj =>
    s'.retained_le_length hj
  have hrmono : ∀ i i' : ℕ, i ≤ i' → i' ≤ s'.length → r i ≤ r i' := by
    intro i i' hii hi'
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h2 i i' hi' hlt)
  have hdown : ∀ (i i' : ℕ) (hii' : i ≤ i') (hi' : i' ≤ s'.length) {W : Scheme.{u}}
      (k : pullback φ (s.structMap (r i)) ⟶ W),
      s'.down hii' ≫ (e i (hii'.trans hi')).hom ≫ k
        = (e i' hi').hom ≫ s.pullbackMap φ (hrmono i i' hii' hi') ≫ k := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base =>
      intro hi W k
      rw [s'.down_self, Category.id_comp, pullbackMap_self, Category.id_comp]
    | succ m hm ih =>
      intro hi W k
      have hm' : m ≤ s'.length := le_trans (Nat.le_succ m) hi
      have hmlt : m < s'.length := lt_of_lt_of_le (Nat.lt_succ_self m) hi
      have hrstep : r m ≤ r (m + 1) := hrmono m (m + 1) (Nat.le_succ m) hi
      have hstep : s'.blowupMap m ≫ (e m hm').hom
          = (e (m + 1) hi).hom ≫ s.pullbackMap φ hrstep := h6 m hmlt hrstep
      have hdec : s'.down (hm.trans (Nat.le_succ m)) = s'.blowupMap m ≫ s'.down hm := by
        rw [s'.blowupMap_eq_down]
        exact (s'.down_trans hm (Nat.le_succ m)).symm
      rw [hdec, Category.assoc, ih hm' k, ← Category.assoc, hstep, Category.assoc,
        pullbackMap_comp_assoc]
  have key : ∀ j : ℕ, ∃ k : ℕ, j ≤ s'.prunedLength → s.retained k = r (s'.retained j) := by
    intro j
    rcases lt_trichotomy j s'.prunedLength with hj | hj | hj
    · have ha : s'.retained j < s'.length := s'.retained_lt_length hj
      have hc : s'.center (s'.retained j) ≠ ⊤ := s'.center_ne_top_of_lt_prunedLength hj
      have hc2 : s.center (r (s'.retained j)) ≠ ⊤ := by
        intro hcc
        apply hc
        rw [h7 (s'.retained j) ha, hcc, Scheme.IdealSheafData.comap_top]
      obtain ⟨k, _, hk2⟩ := s.exists_retained_eq (h1 _ ha) hc2
      exact ⟨k, fun _ => hk2⟩
    · refine ⟨s.prunedLength, fun _ => ?_⟩
      rw [s.retained_prunedLength, hj, s'.retained_prunedLength, h3]
    · exact ⟨0, fun hle' => absurd hle' (not_le.mpr hj)⟩
  choose μ hμ using key
  have hθ : ∀ (j : ℕ) (hj : j ≤ s'.prunedLength),
      (eqToIso (congrArg s.obj (hμ j hj).symm)).hom ≫ s.prune.structMap (μ j)
        = s.structMap (r (s'.retained j)) := by
    intro j hj
    exact comp_congr_right ((eqToIso (congrArg s.obj (hμ j hj).symm)).hom)
      (s.prune_structMap_eq (μ j)) (structMap_eqToIso s (hμ j hj).symm)
  have hEx : ∀ (j : ℕ) (hj : j ≤ s'.prunedLength),
      ∃ v : s'.prune.obj j ≅ pullback φ (s.prune.structMap (μ j)),
        v.hom ≫ pullback.fst φ (s.prune.structMap (μ j))
            = (e (s'.retained j) (hle j hj)).hom ≫
                pullback.fst φ (s.structMap (r (s'.retained j))) ∧
        v.hom ≫ pullback.snd φ (s.prune.structMap (μ j))
            = (e (s'.retained j) (hle j hj)).hom ≫
                pullback.snd φ (s.structMap (r (s'.retained j))) ≫
                  (eqToIso (congrArg s.obj (hμ j hj).symm)).hom := by
    intro j hj
    exact exists_iso_of_iso φ (s.structMap (r (s'.retained j))) (s.prune.structMap (μ j))
      (e (s'.retained j) (hle j hj)) (eqToIso (congrArg s.obj (hμ j hj).symm)) (hθ j hj)
  choose E hEfst0 hEsnd0 using hEx
  have hEfst : ∀ (j : ℕ) (hj : j ≤ s'.prunedLength),
      (E j hj).hom ≫ pullback.fst φ (s.prune.structMap (μ j)) = s'.prune.structMap j := by
    intro j hj
    exact ((hEfst0 j hj).trans (h5 (s'.retained j) (hle j hj))).trans
      (s'.prune_structMap_eq j).symm
  unfold IsPullbackSeq
  refine ⟨μ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hμ j (le_of_lt hj)
    have hlt : s.retained (μ j) < s.retained s.prunedLength := by
      rw [hh, s.retained_prunedLength]
      exact h1 (s'.retained j) (s'.retained_lt_length hj)
    exact s.retained_strictMono.lt_iff_lt.mp hlt
  · intro j k hk hjk
    have hj1 : j ≤ s'.prunedLength := le_of_lt (lt_of_lt_of_le hjk hk)
    have hlt : s.retained (μ j) < s.retained (μ k) := by
      rw [hμ j hj1, hμ k hk]
      exact h2 (s'.retained j) (s'.retained k) (hle k hk) (s'.retained_strictMono hjk)
    exact s.retained_strictMono.lt_iff_lt.mp hlt
  · have hh : s.retained (μ s'.prunedLength) = s.retained s.prunedLength := by
      rw [hμ s'.prunedLength le_rfl, s'.retained_prunedLength, h3, s.retained_prunedLength]
    exact s.retained_strictMono.injective hh
  · intro i hi
    have hi' : i < s.prunedLength := hi
    have hiL : s.retained i < s.length := s.retained_lt_length hi'
    constructor
    · intro hx
      have hne : (s.center (s.retained i)).comap
          (pullback.snd φ (s.structMap (s.retained i))) ≠ ⊤ :=
        (prune_comap_ne_top_iff φ s i).mpr ((ne_top_iff_support_nonempty _).mpr hx)
      obtain ⟨j0, hj0, hrj0⟩ : ∃ j < s'.length, r j = s.retained i := by
        by_contra hcon
        exact h4 (s.retained i) hiL hcon ((ne_top_iff_support_nonempty _).mp hne)
      have hK : (s.center (r j0)).comap (pullback.snd φ (s.structMap (r j0))) ≠ ⊤ :=
        center_comap_ne_top_congr φ s hrj0 hne
      have descentField1 : s'.center j0 ≠ ⊤ := by
        rw [h7 j0 hj0, Scheme.IdealSheafData.comap_comp]
        exact comap_iso_ne_top (e j0 (le_of_lt hj0)) _ hK
      obtain ⟨k, hk1, hk2⟩ := s'.exists_retained_eq hj0 descentField1
      refine ⟨k, hk1, ?_⟩
      apply s.retained_strictMono.injective
      rw [hμ k (le_of_lt hk1), hk2]
      exact hrj0
    · rintro ⟨j, hj, rfl⟩
      refine (ne_top_iff_support_nonempty _).mp ((prune_comap_ne_top_iff φ s (μ j)).mp ?_)
      refine center_comap_ne_top_congr φ s (hμ j (le_of_lt hj)) ?_
      intro hcc
      refine s'.center_ne_top_of_lt_prunedLength hj ?_
      rw [h7 (s'.retained j) (s'.retained_lt_length hj), Scheme.IdealSheafData.comap_comp, hcc,
        Scheme.IdealSheafData.comap_top]
  · exact fun i hi => hEfst i hi
  · intro j hj hr
    have hj1 : j ≤ s'.prunedLength := le_of_lt hj
    have hj2 : j + 1 ≤ s'.prunedLength := hj
    have haj1 : s'.retained (j + 1) ≤ s'.length := hle (j + 1) hj2
    have hstep : s'.retained j ≤ s'.retained (j + 1) := le_of_lt (s'.retained_lt_succ j)
    have hrr : r (s'.retained j) ≤ r (s'.retained (j + 1)) :=
      hrmono (s'.retained j) (s'.retained (j + 1)) hstep haj1
    refine pullback.hom_ext ?_ ?_
    · have hL : (s'.prune.blowupMap j ≫ (E j hj1).hom)
          ≫ pullback.fst φ (s.prune.structMap (μ j)) = s'.prune.structMap (j + 1) := by
        rw [Category.assoc, hEfst j hj1]
        exact (s'.prune.structMap_succ j).symm
      have hR : ((E (j + 1) hj2).hom ≫ s.prune.pullbackMap φ hr)
          ≫ pullback.fst φ (s.prune.structMap (μ j)) = s'.prune.structMap (j + 1) := by
        rw [Category.assoc, BlowupSeq.pullbackMap_fst, hEfst (j + 1) hj2]
      exact hL.trans hR.symm
    · have hL := (Category.assoc (s'.prune.blowupMap j) (E j hj1).hom
            (pullback.snd φ (s.prune.structMap (μ j)))).trans
          (((whisker_eq (s'.prune.blowupMap j) (hEsnd0 j hj1)).trans
              (eq_whisker (s'.prune_blowupMap j) _)).trans
            ((hdown (s'.retained j) (s'.retained (j + 1)) hstep haj1 _).trans
              ((whisker_eq _ (pullbackMap_snd_assoc s φ hrr _)).trans
                (whisker_eq _ (whisker_eq _
                  (down_eqToIso s (hμ j hj1).symm (hμ (j + 1) hj2).symm hrr
                    (s.retained_monotone hr)))))))
      have hR := (Category.assoc (E (j + 1) hj2).hom (s.prune.pullbackMap φ hr)
            (pullback.snd φ (s.prune.structMap (μ j)))).trans
          ((whisker_eq (E (j + 1) hj2).hom
              (BlowupSeq.pullbackMap_snd s.prune φ hr)).trans
            ((comp_assoc_of (hEsnd0 (j + 1) hj2) (s.prune.down hr)).trans
              ((Category.assoc _ _ _).trans
                ((whisker_eq _ (Category.assoc _ _ _)).trans
                  (whisker_eq _ (whisker_eq _
                    (whisker_eq _ (s.prune_down hr))))))))
      exact hL.trans hR.symm
  · intro j hj
    have hj1 : j ≤ s'.prunedLength := le_of_lt hj
    have haj : s'.retained j < s'.length := s'.retained_lt_length hj
    refine Eq.trans ?_ (comap_congr (hEsnd0 j hj1) (s.center (s.retained (μ j)))).symm
    have hA := (center_comap_eqToIso s (hμ j hj1).symm).symm
    have hB := comap_congr_ideal (pullback.snd φ (s.structMap (r (s'.retained j)))) hA
    have hC := comap_congr_ideal (e (s'.retained j) (hle j hj1)).hom hB
    have hD : (s.center (r (s'.retained j))).comap
          ((e (s'.retained j) (hle j hj1)).hom ≫
            pullback.snd φ (s.structMap (r (s'.retained j))))
        = ((s.center (r (s'.retained j))).comap
            (pullback.snd φ (s.structMap (r (s'.retained j))))).comap
              (e (s'.retained j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have hE2 : (s.center (s.retained (μ j))).comap
          ((e (s'.retained j) (hle j hj1)).hom ≫
            pullback.snd φ (s.structMap (r (s'.retained j))) ≫
              (eqToIso (congrArg s.obj (hμ j hj1).symm)).hom)
        = ((s.center (s.retained (μ j))).comap
            (pullback.snd φ (s.structMap (r (s'.retained j))) ≫
              (eqToIso (congrArg s.obj (hμ j hj1).symm)).hom)).comap
                (e (s'.retained j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have hF2 : ((s.center (s.retained (μ j))).comap
          (pullback.snd φ (s.structMap (r (s'.retained j))) ≫
            (eqToIso (congrArg s.obj (hμ j hj1).symm)).hom)).comap
              (e (s'.retained j) (hle j hj1)).hom
        = (((s.center (s.retained (μ j))).comap
            (eqToIso (congrArg s.obj (hμ j hj1).symm)).hom).comap
              (pullback.snd φ (s.structMap (r (s'.retained j))))).comap
                (e (s'.retained j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    exact (((h7 (s'.retained j) haj).trans hD).trans hC).trans (hE2.trans hF2).symm

end IsWeakPullbackSeq

namespace IsPullbackSeq

theorem isWeakPullbackSeq {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSeq X'}
    {s : BlowupSeq X} (h : IsPullbackSeq φ s' s) :
    IsWeakPullbackSeq φ s' s := by
  unfold IsPullbackSeq at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold IsWeakPullbackSeq
  refine ⟨r, e, h1, h2, h3, ?_, h5, h6, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end IsPullbackSeq

end Hironaka
