import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem down_self_eq_id {X : Scheme.{u}} (u : BlowupSeq X) {a : ℕ}
    (h : a ≤ a) : u.down h = 𝟙 (u.obj a) := by
  have h0 : (CategoryTheory.homOfLE h).op = 𝟙 (Opposite.op a) := rfl
  rw [u.down_def, h0, CategoryTheory.Functor.map_id]

theorem BlowupSeq.iso_comp_down {X : Scheme.{u}} (s t : BlowupSeq X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.obj i ≅ t.obj i))
    (hstep : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.blowupMap i = s.blowupMap i ≫ (e i hi.le).hom) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      (e b hb).hom ≫ t.down hab = s.down hab ≫ (e a (hab.trans hb)).hom := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      have ht : t.down (le_refl a) = 𝟙 (t.obj a) := down_self_eq_id t (le_refl a)
      have hs : s.down (le_refl a) = 𝟙 (s.obj a) := down_self_eq_id s (le_refl a)
      rw [ht, hs, Category.comp_id, Category.id_comp]
  | succ n hn ih =>
      intro hb
      have hn' : n ≤ L := Nat.le_of_succ_le hb
      have h1 : n ≤ n + 1 := Nat.le_succ n
      rw [← t.down_trans hn h1, ← s.down_trans hn h1, ← t.blowupMap_eq_down n,
        ← s.blowupMap_eq_down n, ← Category.assoc, hstep n hb, Category.assoc, ih hn']
      simp

theorem BlowupSeq.iso_comp_structMap {X : Scheme.{u}} (s t : BlowupSeq X) (L : ℕ)
    (e : ∀ i : ℕ, i ≤ L → (s.obj i ≅ t.obj i))
    (hstep : ∀ i : ℕ, ∀ hi : i < L,
      (e (i + 1) hi).hom ≫ t.blowupMap i = s.blowupMap i ≫ (e i hi.le).hom)
    (hzero : (e 0 (Nat.zero_le _)).hom ≫ t.isoZero.hom = s.isoZero.hom) :
    ∀ b : ℕ, ∀ hb : b ≤ L, (e b hb).hom ≫ t.structMap b = s.structMap b := by
  intro b hb
  have hd := Hironaka.BlowupSeq.iso_comp_down s t L e hstep 0 b (Nat.zero_le b) hb
  have h0 : (e 0 ((Nat.zero_le b).trans hb)).hom ≫ t.isoZero.hom = s.isoZero.hom := hzero
  rw [Hironaka.BlowupSeq.structMap_def, Hironaka.BlowupSeq.structMap_def, ← Category.assoc,
    hd, Category.assoc, h0]

theorem isPullback_down_of_isPullback_blowupMap {X' X : Scheme.{u}}
    (t : BlowupSeq X') (s : BlowupSeq X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.obj i ⟶ s.obj i))
    (hstep : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.blowupMap i) (s.blowupMap i) (σ i hi.le)) :
    ∀ a b : ℕ, ∀ hab : a ≤ b, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.down hab) (s.down hab) (σ a (hab.trans hb)) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
      intro hb
      rw [down_self_eq_id, down_self_eq_id]
      exact (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  | succ b hab ih =>
      intro hb
      have hlt : b < L := hb
      have key := (hstep b hlt).paste_vert (ih hlt.le)
      have e₁ : t.blowupMap b ≫ t.down hab = t.down (hab.trans (Nat.le_succ b)) := by
        rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.down_trans]
      have e₂ : s.blowupMap b ≫ s.down hab = s.down (hab.trans (Nat.le_succ b)) := by
        rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.down_trans]
      rw [e₁, e₂] at key
      exact key

theorem isPullback_structMap_of_isPullback_blowupMap {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSeq X') (s : BlowupSeq X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.obj i ⟶ s.obj i))
    (hzero : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hstep : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.blowupMap i) (s.blowupMap i) (σ i hi.le)) :
    ∀ b : ℕ, ∀ hb : b ≤ L,
      IsPullback (σ b hb) (t.structMap b) (s.structMap b) g := by
  intro b hb
  have hA := isPullback_down_of_isPullback_blowupMap t s L σ hstep 0 b (Nat.zero_le b) hb
  have hsq : CommSq t.isoZero.hom (σ 0 ((Nat.zero_le b).trans hb)) g s.isoZero.hom :=
    ⟨hzero.symm⟩
  have hB : IsPullback (σ 0 ((Nat.zero_le b).trans hb)) t.isoZero.hom s.isoZero.hom g :=
    (IsPullback.of_horiz_isIso hsq).flip
  rw [t.structMap_def b, s.structMap_def b]
  exact hA.paste_vert hB

theorem surjective_of_isPullback_blowupMap {X' X : Scheme.{u}} (g : X' ⟶ X)
    [AlgebraicGeometry.Surjective g]
    (t : BlowupSeq X') (s : BlowupSeq X) (L : ℕ)
    (σ : ∀ i : ℕ, i ≤ L → (t.obj i ⟶ s.obj i))
    (hzero : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hstep : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (σ (i + 1) hi) (t.blowupMap i) (s.blowupMap i) (σ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (σ i hi) := by
  intro i hi
  have hsq : IsPullback (σ i hi) (t.structMap i) (s.structMap i) g :=
    isPullback_structMap_of_isPullback_blowupMap g t s L σ hzero hstep i hi
  have hg : AlgebraicGeometry.Surjective g := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq.flip hg

namespace IsStrictPullbackSeq

theorem comp {X'' X' X : Scheme.{u}} {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
    {u : BlowupSeq X''} {t : BlowupSeq X'} {s : BlowupSeq X}
    (hu : IsStrictPullbackSeq ψ u t) (ht : IsStrictPullbackSeq φ t s) :
    IsStrictPullbackSeq (ψ ≫ φ) u s := by
  obtain ⟨hl1, σ, hz1, hp1, hc1⟩ := hu
  obtain ⟨hl2, τ, hz2, hp2, hc2⟩ := ht
  have hle : ∀ i : ℕ, i ≤ u.length → i ≤ t.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < u.length → i < t.length := fun i hi => by omega
  refine ⟨hl1.trans hl2, fun i hi => σ i hi ≫ τ i (hle i hi), ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2, ← Category.assoc, hz1, Category.assoc]
  · intro i hi
    exact (hp1 i hi).paste_horiz (hp2 i (hlt i hi))
  · intro i hi
    rw [hc1 i hi, hc2 i (hlt i hi)]
    simp [Scheme.IdealSheafData.comap_comp]

theorem equiv_upper {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSeq X'} {s : BlowupSeq X}
    (h : IsStrictPullbackSeq g t s) (he : t.Equiv t') :
    IsStrictPullbackSeq g t' s := by
  have hlen : t.length = s.length := h.1
  obtain ⟨σ, hzero, hpb, descentField1⟩ := h.2
  have hlen' : t.length = t'.length := he.1
  obtain ⟨e, hezero, hestep, hecen⟩ := he.2
  have hconv : ∀ i : ℕ, i ≤ t'.length → i ≤ t.length := fun i hi => by omega
  refine ⟨hlen'.symm.trans hlen,
    fun i hi => (e i (hconv i hi)).inv ≫ σ i (hconv i hi), ?_, ?_, ?_⟩
  · have key : ((e 0 (hconv 0 (Nat.zero_le t'.length))).inv ≫
        σ 0 (hconv 0 (Nat.zero_le t'.length))) ≫ s.isoZero.hom = t'.isoZero.hom ≫ g := by
      rw [Category.assoc, hzero, Iso.inv_comp_eq, ← Category.assoc, hezero]
    exact key
  · intro i hi
    have hi' : i < t.length := by omega
    have hsq : CommSq (e (i + 1) hi').inv (t'.blowupMap i) (t.blowupMap i) (e i hi'.le).inv := by
      refine ⟨?_⟩
      rw [Iso.inv_comp_eq, ← Category.assoc, hestep i hi', Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact (IsPullback.of_horiz_isIso hsq).paste_horiz (hpb i hi')
  · intro i hi
    have hi' : i < t.length := by omega
    have key : t'.center i = (s.center i).comap ((e i hi'.le).inv ≫ σ i hi'.le) := by
      rw [Scheme.IdealSheafData.comap_comp, ← descentField1 i hi', ← hecen i hi',
        ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact key

theorem equiv_lower {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSeq X'} {s s' : BlowupSeq X}
    (h : IsStrictPullbackSeq g t s) (he : s.Equiv s') :
    IsStrictPullbackSeq g t s' := by
  obtain ⟨hl1, σ, hz1, hp1, hc1⟩ := h
  obtain ⟨hl2, e, hz2, hp2, hc2⟩ := he
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s.length := fun i hi => by omega
  have hlt : ∀ i : ℕ, i < t.length → i < s.length := fun i hi => by omega
  refine ⟨hl1.trans hl2, fun i hi => σ i hi ≫ (e i (hle i hi)).hom, ?_, ?_, ?_⟩
  · rw [Category.assoc, hz2]
    exact hz1
  · intro i hi
    refine (hp1 i hi).paste_horiz ?_
    exact IsPullback.of_horiz_isIso ⟨hp2 i (hlt i hi)⟩
  · intro i hi
    have h2 := hc2 i (hlt i hi)
    rw [hc1 i hi, ← h2]
    simp [Scheme.IdealSheafData.comap_comp]

private theorem structMap_zero_eq_isoZero {X : Scheme.{u}} (s : BlowupSeq X) :
    s.structMap 0 = s.isoZero.hom := by
  rw [BlowupSeq.structMap_def, down_self_eq_id s (le_refl 0), Category.id_comp]

private theorem blowupMap_comp_structMap {X : Scheme.{u}} (s : BlowupSeq X) (i : ℕ) :
    s.blowupMap i ≫ s.structMap i = s.structMap (i + 1) := by
  rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.structMap_down]

theorem unique {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSeq X'} {s : BlowupSeq X}
    (h : IsStrictPullbackSeq g t s) (h' : IsStrictPullbackSeq g t' s) :
    t.Equiv t' := by
  obtain ⟨hl, σ, hz, hp, hc⟩ := h
  obtain ⟨hl', τ, hz', hp', hc'⟩ := h'
  have hlen : t.length ≤ t'.length := le_of_eq (hl.trans hl'.symm)
  have hA : ∀ i : ℕ, ∀ hi : i ≤ t.length,
      IsPullback (σ i hi) (t.structMap i) (s.structMap i) g :=
    isPullback_structMap_of_isPullback_blowupMap g t s t.length σ hz hp
  have hB : ∀ i : ℕ, ∀ hi : i ≤ t'.length,
      IsPullback (τ i hi) (t'.structMap i) (s.structMap i) g :=
    isPullback_structMap_of_isPullback_blowupMap g t' s t'.length τ hz' hp'
  have key : ∀ i : ℕ, ∀ hi : i ≤ t.length, ∃ e : t.obj i ≅ t'.obj i,
      e.hom ≫ τ i (hi.trans hlen) = σ i hi ∧ e.hom ≫ t'.structMap i = t.structMap i :=
    fun i hi =>
      ⟨(hA i hi).isoIsPullback _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_fst _ _ (hB i (hi.trans hlen)),
        (hA i hi).isoIsPullback_hom_snd _ _ (hB i (hi.trans hlen))⟩
  choose e he1 he2 using key
  refine ⟨hl.trans hl'.symm, e, ?_, ?_, ?_⟩
  · have h0 := he2 0 (Nat.zero_le t.length)
    rwa [structMap_zero_eq_isoZero t', structMap_zero_eq_isoZero t] at h0
  · intro i hi
    have hi2 : i < t'.length := lt_of_lt_of_le hi hlen
    refine (hB i (hi.le.trans hlen)).hom_ext ?_ ?_
    · have w1 : τ (i + 1) hi2 ≫ s.blowupMap i = t'.blowupMap i ≫ τ i hi2.le :=
        (hp' i hi2).w
      have w2 : σ (i + 1) hi ≫ s.blowupMap i = t.blowupMap i ≫ σ i hi.le := (hp i hi).w
      rw [Category.assoc, Category.assoc, ← w1, he1 i hi.le, ← Category.assoc,
        he1 (i + 1) hi]
      exact w2
    · rw [Category.assoc, Category.assoc, blowupMap_comp_structMap t' i,
        he2 (i + 1) hi, he2 i hi.le, blowupMap_comp_structMap t i]
  · intro i hi
    have hi2 : i < t'.length := lt_of_lt_of_le hi hlen
    rw [hc' i hi2, hc i hi, ← he1 i hi.le]
    simp [Scheme.IdealSheafData.comap_comp]

theorem center_eq_top {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSeq X'} {s : BlowupSeq X}
    (h : IsStrictPullbackSeq g t s) (i : ℕ) (hi : i < s.length)
    (hs : s.center i = ⊤) : t.center i = ⊤ := by
  obtain ⟨hlen, σ, -, -, descentField1⟩ := h
  have hi' : i < t.length := by omega
  rw [descentField1 i hi', hs, Scheme.IdealSheafData.comap_top]

theorem center_ne_top_of_center_ne_top {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : BlowupSeq X'} {s : BlowupSeq X}
    (h : IsStrictPullbackSeq g t s)
    (ht : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨hlen, _, _, _, descentField1⟩ := h
  intro i hi htop
  have hi' : i < t.length := by omega
  refine ht i hi' ?_
  rw [descentField1 i hi', htop]
  simp

private theorem idealSheafData_eq_top_of_comap_eq_top {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    [AlgebraicGeometry.Surjective f] (I : Z.IdealSheafData)
    (h : I.comap f = ⊤) : I = ⊤ := by
  refine (Scheme.IdealSheafData.support_eq_bot_iff I).mp ?_
  have hsup := Scheme.IdealSheafData.support_comap I f
  rw [h, Scheme.IdealSheafData.support_top] at hsup
  refine TopologicalSpace.Closeds.coe_eq_empty.mp (Set.eq_empty_of_forall_notMem ?_)
  intro z hz
  obtain ⟨y, hy⟩ := f.surjective z
  rw [← hy] at hz
  have h2 : y ∈ (⊥ : TopologicalSpace.Closeds ↥Y) := by
    rw [hsup]
    exact hz
  exact h2

theorem center_eq_top_iff {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g]
    {t : BlowupSeq X'} {s : BlowupSeq X}
    (h : IsStrictPullbackSeq g t s) (i : ℕ) (hi : i < s.length) :
    t.center i = ⊤ ↔ s.center i = ⊤ := by
  refine ⟨?_, fun hs => center_eq_top h i hi hs⟩
  intro ht
  obtain ⟨hlen, σ, hzero, hpb, descentField1⟩ := h
  have hi' : i < t.length := by omega
  have hsurj : AlgebraicGeometry.Surjective (σ i hi'.le) :=
    surjective_of_isPullback_blowupMap g t s t.length σ hzero hpb i hi'.le
  have hc := descentField1 i hi'
  rw [ht] at hc
  exact idealSheafData_eq_top_of_comap_eq_top (σ i hi'.le) (s.center i) hc.symm

end IsStrictPullbackSeq

end Hironaka
