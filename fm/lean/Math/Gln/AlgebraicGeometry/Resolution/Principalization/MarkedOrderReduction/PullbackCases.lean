import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace Hironaka

namespace PullbackComparison

private theorem base_comp_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem eqToHom_base_trans {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem eqToHom_base_self {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem inv_base_hom_base {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem eqToHom_base_mem_support_center {X : Scheme.{u}} (d : BlowupData X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem proj_base_eqToHom_base {X : Scheme.{u}} (d : BlowupData X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section OneStep

private def oneStepMap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X) (t' : BlowupData Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.toSeq.length → (t'.toSeq.obj j ⟶ t.toSeq.obj j)
  | 0, _ =>
      eqToHom (t'.toSeq_obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.toSeq_obj 0).symm
  | 1, _ => eqToHom (t'.toSeq_obj 1) ≫ q ≫ eqToHom (t.toSeq_obj 1).symm
  | (_ + 2), h => absurd h (by rw [BlowupData.toSeq_length, ht']; omega)

private theorem oneStep_idx_length {X Y : Scheme.{u}} (t : BlowupData X) (t' : BlowupData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.toSeq.length = t.toSeq.length := by
  rw [BlowupData.toSeq_length, BlowupData.toSeq_length, ht', ht]

private theorem oneStep_idx_lt {X Y : Scheme.{u}} (t : BlowupData X) (t' : BlowupData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.toSeq.length → j < t.toSeq.length := by
  intro j hj
  rw [oneStep_idx_length t t' ht ht'] at hj
  exact hj

private theorem oneStep_idx_strictMono {Y : Scheme.{u}} (t' : BlowupData Y)
    (_ht' : t'.length = 1) : ∀ j : ℕ, j < t'.toSeq.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem oneStep_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (t' : BlowupData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.toSeq.length),
      IsPullback (oneStepMap g t t' ht' q j hj) (t'.toSeq.structMap j) (t.toSeq.structMap j) g := by
  have hlen : t'.toSeq.length = 1 := by rw [BlowupData.toSeq_length, ht']
  have hzero : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have hs0' : t'.toSeq.structMap 0 = t'.isoZero.hom := by
    rw [BlowupData.toSeq_structMap, BlowupData.proj_zero]
  have hs0 : t.toSeq.structMap 0 = t.isoZero.hom := by
    rw [BlowupData.toSeq_structMap, BlowupData.proj_zero]
  have hs1' : t'.toSeq.structMap 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [BlowupData.toSeq_structMap]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [BlowupData.proj_succ, BlowupData.proj_zero]
  have hs1 : t.toSeq.structMap 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [BlowupData.toSeq_structMap]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [BlowupData.proj_succ, BlowupData.proj_zero]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have hmap : oneStepMap g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.toSeq_obj 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [hmap, hs0, hs0']
    exact hzero
  · have hmap : oneStepMap g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.toSeq_obj 1).symm)).trans (Category.comp_id q)
    rw [hmap, hs1, hs1']
    exact hq.paste_vert hzero

private theorem oneStep_step {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (t' : BlowupData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.toSeq.length),
      t'.toSeq.blowupMap j ≫ oneStepMap g t t' ht' q j (le_of_lt hj) =
        oneStepMap g t t' ht' q (j + 1) hj ≫
          t.toSeq.down (le_of_lt (oneStep_idx_strictMono t' ht' j hj)) := by
  intro j hj
  have hlen : t'.toSeq.length = t'.length := t'.toSeq_length
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.toSeq.blowupMap 0 = t'.map 0 := t'.toSeq_blowupMap 0
  have h2 : t.toSeq.down (le_of_lt (oneStep_idx_strictMono t' ht' 0 hj)) = t.map 0 :=
    (t.toSeq.blowupMap_eq_down 0).symm.trans (t.toSeq_blowupMap 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem oneStep_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (t' : BlowupData Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (descentField1 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.toSeq.length),
      t'.toSeq.center j = (t.toSeq.center j).comap (oneStepMap g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.toSeq.length = 1 := by rw [BlowupData.toSeq_length, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hmap : oneStepMap g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.toSeq_obj 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [hmap, BlowupData.toSeq_center, BlowupData.toSeq_center]
  exact descentField1

private theorem oneStep_center_ne_top {Y : Scheme.{u}} (t' : BlowupData Y)
    (ht' : t'.length = 1) (hne : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.toSeq.length → t'.toSeq.center j ≠ ⊤ := by
  have hlen : t'.toSeq.length = 1 := by rw [BlowupData.toSeq_length, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [BlowupData.toSeq_center]
  exact hne

private theorem oneStep_omitted {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (t' : BlowupData Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.toSeq.length → (∀ j : ℕ, j < t'.toSeq.length → j ≠ i) →
      ∀ z : ↥(t.toSeq.obj i), z ∈ (t.toSeq.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.toSeq.structMap i).base z := by
  have hlen : t.toSeq.length = 1 := t.toSeq_length.trans ht
  have hlen' : t'.toSeq.length = 1 := t'.toSeq_length.trans ht'
  intro i hi hmiss
  have hi0 : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.toSeq.length := by omega
  exact absurd hi0.symm (hmiss 0 h0)

def ofOneStep {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X) (t' : BlowupData Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (descentField1 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (hne : t'.center 0 ≠ ⊤) :
    PullbackComparison g t'.toSeq t.toSeq where
  idx := fun j => j
  map := oneStepMap g t t' ht' q
  idx_length := oneStep_idx_length t t' ht ht'
  idx_lt := oneStep_idx_lt t t' ht ht'
  idx_strictMono := oneStep_idx_strictMono t' ht'
  isPullback := oneStep_isPullback g t t' ht ht' q hq
  step := oneStep_step g t t' ht ht' q hq
  center_comap := oneStep_center_comap g t t' ht ht' q descentField1
  center_ne_top := oneStep_center_ne_top t' ht' hne
  omitted := oneStep_omitted g t t' ht ht'

end OneStep

theorem comap_eq_top_of_dead {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (hdead : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (hdead (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section Dead

private def Dead {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem deadStep_isIso {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : IsBlowup (t.map i) (t.center i) := t.isBlowup i hi
  have htop : (t.center i).comap u = ⊤ :=
    comap_eq_top_of_dead g (t.proj i) (t.center i) (hdead i hi) u hu
  have hEC : IsEffectiveCartier ((t.center i).comap u) := by
    rw [htop]
    exact isEffectiveCartier_top Y
  obtain ⟨k, hk, -⟩ := hB.existsUnique Y u hEC
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have hEC2 : IsEffectiveCartier ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact isEffectiveCartier_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.hom_ext hEC2 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def markedOrderReductionDef4 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := deadStep_isIso g t hdead i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem deadStep_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (markedOrderReductionDef4 g t hdead i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := deadStep_isIso g t hdead i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have hpaste := hsq.paste_vert hu
  simp only [Category.comp_id] at hpaste
  rw [BlowupData.proj_succ]
  exact hpaste

private theorem deadLift_zero_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.proj_zero]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.proj_zero]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def markedOrderReductionDef1 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, deadLift_zero_isPullback g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let prev := markedOrderReductionDef1 g t hdead i hi.le
      ⟨markedOrderReductionDef4 g t hdead i hi prev.1 prev.2, deadStep_isPullback g t hdead i hi prev.1 prev.2⟩

private noncomputable def markedOrderReductionDef5 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) : Y ⟶ t.obj t.length :=
  (markedOrderReductionDef1 g t hdead t.length le_rfl).1

private theorem dead_objEq {Y : Scheme.{u}} (e : BlowupData Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.toSeq.length) : e.toSeq.obj j = e.obj 0 := by
  have hlen : e.toSeq.length = 0 := e.toSeq_length.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.toSeq_obj 0

private noncomputable def markedOrderReductionDef3 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.toSeq.length) : e.toSeq.obj j ⟶ t.toSeq.obj t.length :=
  eqToHom (dead_objEq e he j hj) ≫ e.isoZero.hom ≫ markedOrderReductionDef5 g t hdead ≫
    eqToHom (t.toSeq_obj t.length).symm

private theorem dead_idx_length {X : Scheme.{u}} (t : BlowupData X) :
    t.length = t.toSeq.length := (t.toSeq_length).symm

private theorem dead_idx_lt {X Y : Scheme.{u}} (t : BlowupData X) (e : BlowupData Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.toSeq.length → t.length < t.toSeq.length := by
  intro j hj
  rw [BlowupData.toSeq_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem dead_idx_strictMono {X Y : Scheme.{u}} (t : BlowupData X) (e : BlowupData Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.toSeq.length → t.length < t.length := by
  intro j hj
  rw [BlowupData.toSeq_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem dead_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.toSeq.length),
      IsPullback (markedOrderReductionDef3 g t hdead e he j hj) (e.toSeq.structMap j)
        (t.toSeq.structMap t.length) g := by
  have hlen : e.toSeq.length = 0 := e.toSeq_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (markedOrderReductionDef5 g t hdead) (𝟙 Y) (t.proj t.length) g :=
    (markedOrderReductionDef1 g t hdead t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have hmap : markedOrderReductionDef3 g t hdead e he 0 hj = e.isoZero.hom ≫ markedOrderReductionDef5 g t hdead := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ markedOrderReductionDef5 g t hdead ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ markedOrderReductionDef5 g t hdead
    simp
  have hs : e.toSeq.structMap 0 = e.isoZero.hom :=
    (e.toSeq_structMap 0).trans e.proj_zero
  have hf : t.toSeq.structMap t.length = t.proj t.length := t.toSeq_structMap t.length
  rw [hmap, hs, hf]
  exact hcomp

private theorem dead_step {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSeq.length),
      e.toSeq.blowupMap j ≫ markedOrderReductionDef3 g t hdead e he j (le_of_lt hj) =
        markedOrderReductionDef3 g t hdead e he (j + 1) hj ≫
          t.toSeq.down (le_of_lt (dead_idx_strictMono t e he j hj)) := by
  intro j hj
  have hlen : e.toSeq.length = 0 := e.toSeq_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem dead_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X) (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSeq.length),
      e.toSeq.center j =
        (t.toSeq.center t.length).comap (markedOrderReductionDef3 g t hdead e he j (le_of_lt hj)) := by
  have hlen : e.toSeq.length = 0 := e.toSeq_length.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem dead_center_ne_top {Y : Scheme.{u}} (e : BlowupData Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.toSeq.length → e.toSeq.center j ≠ ⊤ := by
  intro j hj
  rw [BlowupData.toSeq_length, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem dead_omitted {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) (e : BlowupData Y) (_he : e.length = 0) :
    ∀ i : ℕ, i < t.toSeq.length → (∀ j : ℕ, j < e.toSeq.length → t.length ≠ i) →
      ∀ z : ↥(t.toSeq.obj i), z ∈ (t.toSeq.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.toSeq.structMap i).base z := by
  intro i hi _hmiss z hz x'
  have hi' : i < t.length := by
    rwa [BlowupData.toSeq_length] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [BlowupData.toSeq_center] at hz
  have hne := hdead i hi' z hz' x'
  rwa [BlowupData.toSeq_structMap]

noncomputable def markedOrderReductionDef7 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X)
    (hdead : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : BlowupData Y) (he : e.length = 0) :
    PullbackComparison g e.toSeq t.toSeq where
  idx := fun _ => t.length
  map := markedOrderReductionDef3 g t hdead e he
  idx_length := dead_idx_length t
  idx_lt := dead_idx_lt t e he
  idx_strictMono := dead_idx_strictMono t e he
  isPullback := dead_isPullback g t hdead e he
  step := dead_step g t hdead e he
  center_comap := dead_center_comap g t hdead e he
  center_ne_top := dead_center_ne_top e he
  omitted := dead_omitted g t hdead e he

end Dead

section Tail

private theorem tail_objEq {X' : Scheme.{u}} (s' : BlowupData X')
    (n : BlowupData (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.toSeq.length) :
    s'.toSeq.obj j = (s'.concat n).toSeq.obj j := by
  rw [BlowupData.toSeq_length] at hj
  rw [BlowupData.toSeq_obj s' j, BlowupData.toSeq_obj (s'.concat n) j,
    BlowupData.concat_obj_le s' n hj]

private theorem tail_le {X' : Scheme.{u}} (s' : BlowupData X')
    (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.toSeq.length) :
    j ≤ (s'.concat n).toSeq.length := by
  rw [BlowupData.toSeq_length] at hj
  rw [BlowupData.toSeq_length, BlowupData.concat_length, hn]
  omega

private noncomputable def tailMap {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) (j : ℕ) (hj : j ≤ s'.toSeq.length) :
    s'.toSeq.obj j ⟶ s.obj (c.idx j) :=
  eqToHom (tail_objEq s' n j hj) ≫ c.map j (tail_le s' n hn j hj)

private theorem tail_idx_length {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) : c.idx s'.toSeq.length = s.length := by
  have h1 : (s'.concat n).toSeq.length = s'.toSeq.length := by
    rw [BlowupData.toSeq_length, BlowupData.toSeq_length, BlowupData.concat_length, hn]
    omega
  rw [← h1]
  exact c.idx_length

private theorem tail_idx_lt {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    ∀ j : ℕ, j < s'.toSeq.length → c.idx j < s.length := by
  intro j hj
  rw [BlowupData.toSeq_length] at hj
  have h : j < (s'.concat n).toSeq.length := by
    rw [BlowupData.toSeq_length, BlowupData.concat_length, hn]
    omega
  exact c.idx_lt j h

private theorem tail_idx_strictMono {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    ∀ j : ℕ, j < s'.toSeq.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [BlowupData.toSeq_length] at hj
  refine c.idx_strictMono j ?_
  rw [BlowupData.toSeq_length, BlowupData.concat_length, hn]
  omega

private theorem tailIsPullback_eqToHom_cancel {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem tailIsPullback_struct {X' : Scheme.{u}} (s' : BlowupData X')
    (n : BlowupData (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.toSeq.length) :
    eqToHom (tail_objEq s' n j hj) ≫ (s'.concat n).toSeq.structMap j = s'.toSeq.structMap j := by
  have hjl : j ≤ s'.length := by rwa [BlowupData.toSeq_length] at hj
  have h1 : (s'.concat n).toSeq.structMap j = (s'.concat n).proj j :=
    BlowupData.toSeq_structMap (s'.concat n) j
  have h2 : s'.toSeq.structMap j = s'.proj j := BlowupData.toSeq_structMap s' j
  rw [h1, h2, BlowupData.concat_proj_le s' n hjl]
  exact tailIsPullback_eqToHom_cancel _ _ _

private theorem tail_isPullback {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    ∀ (j : ℕ) (hj : j ≤ s'.toSeq.length),
      IsPullback (tailMap φ s' s n hn c j hj) (s'.toSeq.structMap j) (s.structMap (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (tail_le s' n hn j hj)
  have hsq : CommSq (eqToHom (tail_objEq s' n j hj)) (s'.toSeq.structMap j)
      ((s'.concat n).toSeq.structMap j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact tailIsPullback_struct s' n j hj
  have hiso : IsPullback (eqToHom (tail_objEq s' n j hj)) (s'.toSeq.structMap j)
      ((s'.concat n).toSeq.structMap j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have hpaste := hiso.paste_horiz hc
  rw [Category.id_comp] at hpaste
  exact hpaste

private theorem comp_eqToHom_eq_eqToHom_comp {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem tail_step {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    ∀ (j : ℕ) (hj : j < s'.toSeq.length),
      s'.toSeq.blowupMap j ≫ tailMap φ s' s n hn c j (le_of_lt hj) =
        tailMap φ s' s n hn c (j + 1) hj ≫
          s.down (le_of_lt (tail_idx_strictMono φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupData.toSeq_length] at hj
  have hjc : j < (s'.concat n).toSeq.length := by
    rw [BlowupData.toSeq_length, BlowupData.concat_length, hn]
    omega
  have hkey : s'.toSeq.blowupMap j ≫ eqToHom (tail_objEq s' n j (le_of_lt hj)) =
      eqToHom (tail_objEq s' n (j + 1) hj) ≫ (s'.concat n).toSeq.blowupMap j := by
    refine comp_eqToHom_eq_eqToHom_comp (s'.toSeq.blowupMap j) ((s'.concat n).toSeq.blowupMap j)
      (tail_objEq s' n (j + 1) hj) (tail_objEq s' n j (le_of_lt hj)) ?_
    rw [BlowupData.toSeq_blowupMap, BlowupData.toSeq_blowupMap]
    exact BlowupData.concat_map_lt s' n hjl
  have hstep : (s'.concat n).toSeq.blowupMap j ≫ c.map j (tail_le s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (tail_le s' n hn (j + 1) hj) ≫
        s.down (le_of_lt (tail_idx_strictMono φ s' s n hn c j hj)) := c.step j hjc
  show s'.toSeq.blowupMap j ≫
      eqToHom (tail_objEq s' n j (le_of_lt hj)) ≫ c.map j (tail_le s' n hn j (le_of_lt hj)) =
    (eqToHom (tail_objEq s' n (j + 1) hj) ≫ c.map (j + 1) (tail_le s' n hn (j + 1) hj)) ≫
      s.down (le_of_lt (tail_idx_strictMono φ s' s n hn c j hj))
  rw [← Category.assoc, hkey, Category.assoc, hstep, Category.assoc]

private theorem tail_cc_cancel {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem tail_center_comap {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    ∀ (j : ℕ) (hj : j < s'.toSeq.length),
      s'.toSeq.center j = (s.center (c.idx j)).comap (tailMap φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupData.toSeq_length] at hj
  have hj' : j < (s'.concat n).toSeq.length := by
    rw [BlowupData.toSeq_length, BlowupData.concat_length, hn]
    omega
  have hc : (s'.concat n).toSeq.center j =
      (s.center (c.idx j)).comap (c.map j (tail_le s' n hn j (le_of_lt hj))) :=
    c.center_comap j hj'
  show s'.toSeq.center j =
      (s.center (c.idx j)).comap
        (eqToHom (tail_objEq s' n j (le_of_lt hj)) ≫ c.map j (tail_le s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, BlowupData.toSeq_center s' j,
    BlowupData.toSeq_center (s'.concat n) j, BlowupData.concat_center_lt s' n hjl]
  exact (tail_cc_cancel _ _ _).symm

private theorem tail_center_ne_top {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    ∀ j : ℕ, j < s'.toSeq.length → s'.toSeq.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [BlowupData.toSeq_length] at hj
  have hjc : j < (s'.concat n).toSeq.length := by
    rw [BlowupData.toSeq_length, BlowupData.concat_length, hn]
    omega
  have hne := c.center_ne_top j hjc
  rw [BlowupData.toSeq_center, BlowupData.concat_center_lt s' n hjl] at hne
  rw [BlowupData.toSeq_center]
  intro htop
  rw [htop] at hne
  exact hne (Scheme.IdealSheafData.comap_top _)

private theorem tail_omitted {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.toSeq.length → c.idx j ≠ i) →
      ∀ z : ↥(s.obj i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.structMap i).base z := by
  intro i hi hmiss
  refine c.omitted i hi ?_
  intro j hj
  refine hmiss j ?_
  rw [BlowupData.toSeq_length, BlowupData.concat_length, hn] at hj
  rw [BlowupData.toSeq_length]
  omega

noncomputable def ofConcatEmpty {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupSeq X) (n : BlowupData (s'.obj s'.length)) (hn : n.length = 0)
    (c : PullbackComparison φ (s'.concat n).toSeq s) :
    PullbackComparison φ s'.toSeq s where
  idx := c.idx
  map := tailMap φ s' s n hn c
  idx_length := tail_idx_length φ s' s n hn c
  idx_lt := tail_idx_lt φ s' s n hn c
  idx_strictMono := tail_idx_strictMono φ s' s n hn c
  isPullback := tail_isPullback φ s' s n hn c
  step := tail_step φ s' s n hn c
  center_comap := tail_center_comap φ s' s n hn c
  center_ne_top := tail_center_ne_top φ s' s n hn c
  omitted := tail_omitted φ s' s n hn c

end Tail

section Lifts

theorem isIso_pullback_snd_of_comap_eq_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : IsBlowup π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have hEC : IsEffectiveCartier (I.comap u) := by
    rw [htop]
    exact isEffectiveCartier_top Y
  obtain ⟨k, hk, -⟩ := hB.existsUnique Y u hEC
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have hEC2 : IsEffectiveCartier (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact isEffectiveCartier_comap_top _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.hom_ext hEC2 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem exists_lift_of_comap_eq_top {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : IsBlowup π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := isIso_pullback_snd_of_comap_eq_top hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem exists_lift_succ_of_comap_center_eq_top {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : BlowupData X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, hv, hvc⟩ := exists_lift_of_comap_eq_top (t.isBlowup i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have hpaste := hv.paste_vert hu
  simp only [Category.comp_id] at hpaste
  rw [BlowupData.proj_succ]
  exact hpaste

theorem exists_lift_of_forall_comap_eq_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, deadLift_zero_isPullback g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, hv, -⟩ :=
        exists_lift_succ_of_comap_center_eq_top g t i hi' u hu (h i hi' u hu)
      exact ⟨v, hv⟩

theorem exists_lift_of_dead {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : BlowupData X)
    (hdead : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(markedOrderReductionDef1 g t hdead i hi).1, (markedOrderReductionDef1 g t hdead i hi).2⟩

theorem dead_of_comap_eq_top {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((base_comp_apply hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.mem_support_comap.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have hmem' : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at hmem'
  simp at hmem'

theorem dead_of_exists_lift_comap_eq_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact dead_of_comap_eq_top g (t.proj i) (t.center i) u hu htop

theorem dead_of_forall_comap_eq_top {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine dead_of_exists_lift_comap_eq_top g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := exists_lift_of_forall_comap_eq_top g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section Skip

private theorem exists_mem_support_center_concat {X : Scheme.{u}} (s : BlowupData X)
    (n : BlowupData (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.concat n).obj (s.length + i)),
        z' ∈ ((s.concat n).center (s.length + i)).support ∧
          ((s.concat n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.concat n).obj s.length = s.obj s.length :=
      BlowupData.concat_obj_le s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [BlowupData.concat_center_junction]
      refine Scheme.IdealSheafData.mem_support_comap.mpr ?_
      rw [eqToHom_base_trans, eqToHom_base_self]
      refine Scheme.IdealSheafData.mem_support_comap.mpr ?_
      rw [inv_base_hom_base]
      exact hz
    · rw [BlowupData.concat_proj_le s n (le_refl s.length), base_comp_apply,
        eqToHom_base_trans, eqToHom_base_self, BlowupData.proj_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.concat n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := BlowupData.concat_obj_gt s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.concat n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [BlowupData.concat_center_gt s n hgt]
      refine Scheme.IdealSheafData.mem_support_comap.mpr ?_
      rw [eqToHom_base_trans]
      exact eqToHom_base_mem_support_center n hsub.symm _ z hz
    · rw [BlowupData.concat_proj_gt s n hgt, base_comp_apply, base_comp_apply,
        eqToHom_base_trans, proj_base_eqToHom_base n hsub.symm]

private theorem dead_topMap {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupData X) (n : BlowupData (s.obj s.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (hmiss : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.concat n).obj i), z ∈ ((s.concat n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.concat n).proj i).base z) :
    Dead c.topMap n := by
  intro i hi z hz y hyeq
  obtain ⟨z', hz', hp⟩ := exists_mem_support_center_concat s n i z hz
  have hst : s.toSeq.structMap s.toSeq.length = s.proj s.length :=
    BlowupData.toSeq_structMap s s.length
  have hw : c.topMap ≫ s.toSeq.structMap s.toSeq.length
      = s'.toSeq.structMap s'.toSeq.length ≫ φ := c.topMap_isPullback.w
  have h0 := congrArg (fun f : s'.toSeq.obj s'.toSeq.length ⟶ X => f.base y) hw
  have hA := base_comp_apply c.topMap (s.toSeq.structMap s.toSeq.length) y
  have hB := base_comp_apply (s'.toSeq.structMap s'.toSeq.length) φ y
  have h1 : (s.toSeq.structMap s.toSeq.length).base (c.topMap.base y)
      = φ.base ((s'.toSeq.structMap s'.toSeq.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.toSeq.structMap s.toSeq.length).base (c.topMap.base y)
      = (s.proj s.length).base (c.topMap.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.topMap.base y)) hst
  refine hmiss (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.toSeq.structMap s'.toSeq.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) hyeq).trans hp.symm)

private theorem exists_top_lift_of_dead {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  exists_lift_of_forall_comap_eq_top g t
    (fun i hi u hu => comap_eq_top_of_dead g (t.proj i) (t.center i) (hdead i hi) u hu)
    t.length le_rfl

private noncomputable def markedOrderReductionDef6 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) : Y ⟶ t.obj t.length :=
  (exists_top_lift_of_dead g t hdead).choose

private theorem deadTopLift_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) :
    IsPullback (markedOrderReductionDef6 g t hdead) (𝟙 Y) (t.proj t.length) g :=
  (exists_top_lift_of_dead g t hdead).choose_spec

private noncomputable def markedOrderReductionDef2 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.toSeq.length) : e.toSeq.obj j ⟶ t.toSeq.obj t.length :=
  eqToHom (dead_objEq e he j hj) ≫ e.isoZero.hom ≫ markedOrderReductionDef6 g t hdead ≫
    eqToHom (t.toSeq_obj t.length).symm

private theorem deadLiftMap_isPullback {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.toSeq.length),
      IsPullback (markedOrderReductionDef2 g t hdead e he j hj) (e.toSeq.structMap j)
        (t.toSeq.structMap t.length) g := by
  have hlen : e.toSeq.length = 0 := e.toSeq_length.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (markedOrderReductionDef6 g t hdead) (𝟙 Y) (t.proj t.length) g :=
    deadTopLift_isPullback g t hdead
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have hmap : markedOrderReductionDef2 g t hdead e he 0 hj =
      e.isoZero.hom ≫ markedOrderReductionDef6 g t hdead := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ markedOrderReductionDef6 g t hdead ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ markedOrderReductionDef6 g t hdead
    simp
  have hs : e.toSeq.structMap 0 = e.isoZero.hom :=
    (e.toSeq_structMap 0).trans e.proj_zero
  have hf : t.toSeq.structMap t.length = t.proj t.length := t.toSeq_structMap t.length
  rw [hmap, hs, hf]
  exact hcomp

private theorem deadLiftMap_step {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSeq.length),
      e.toSeq.blowupMap j ≫ markedOrderReductionDef2 g t hdead e he j (le_of_lt hj) =
        markedOrderReductionDef2 g t hdead e he (j + 1) hj ≫
          t.toSeq.down (le_of_lt (dead_idx_strictMono t e he j hj)) := by
  intro j hj
  have hlen : e.toSeq.length = 0 := e.toSeq_length.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem deadLiftMap_center_comap {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.toSeq.length),
      e.toSeq.center j =
        (t.toSeq.center t.length).comap (markedOrderReductionDef2 g t hdead e he j (le_of_lt hj)) := by
  have hlen : e.toSeq.length = 0 := e.toSeq_length.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def markedOrderReductionDef8 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : BlowupData X)
    (hdead : Dead g t) (e : BlowupData Y) (he : e.length = 0) :
    PullbackComparison g e.toSeq t.toSeq where
  idx := fun _ => t.length
  map := markedOrderReductionDef2 g t hdead e he
  idx_length := dead_idx_length t
  idx_lt := dead_idx_lt t e he
  idx_strictMono := dead_idx_strictMono t e he
  isPullback := deadLiftMap_isPullback g t hdead e he
  step := deadLiftMap_step g t hdead e he
  center_comap := deadLiftMap_center_comap g t hdead e he
  center_ne_top := dead_center_ne_top e he
  omitted := dead_omitted g t hdead e he

theorem nonempty_concatSkip {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupData X) (n : BlowupData (s.obj s.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (hmiss : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.concat n).obj i), z ∈ ((s.concat n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.concat n).proj i).base z) :
    Nonempty (PullbackComparison φ s'.toSeq (s.concat n).toSeq) := by
  have hdead : Dead c.topMap n := dead_topMap φ s' s n c hmiss
  have hE : (emptyBlowupData (s'.obj s'.length)).length = 0 :=
    emptyBlowupData_length (s'.obj s'.length)
  have e₀ : PullbackComparison c.topMap (emptyBlowupData (s'.obj s'.length)).toSeq n.toSeq :=
    markedOrderReductionDef8 c.topMap n hdead (emptyBlowupData (s'.obj s'.length)) hE
  exact ⟨ofConcatEmpty φ s' (s.concat n).toSeq (emptyBlowupData (s'.obj s'.length)) hE
    (PullbackComparison.concat s n s' (emptyBlowupData (s'.obj s'.length)) c e₀)⟩

noncomputable def concatSkip {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupData X')
    (s : BlowupData X) (n : BlowupData (s.obj s.length))
    (c : PullbackComparison φ s'.toSeq s.toSeq)
    (hmiss : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.concat n).obj i), z ∈ ((s.concat n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.concat n).proj i).base z) :
    PullbackComparison φ s'.toSeq (s.concat n).toSeq :=
  (nonempty_concatSkip φ s' s n c hmiss).some

end Skip

end PullbackComparison

end Hironaka

end
