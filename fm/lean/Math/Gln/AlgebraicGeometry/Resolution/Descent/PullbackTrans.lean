import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem mem_support_comap {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (x : ↥A) : x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

private theorem support_nonempty_iff {W V Y T : Scheme.{u}} (u : V ⟶ Y) (c : W ⟶ V)
    [AlgebraicGeometry.Surjective c] (g : T ⟶ Y) (I : T.IdealSheafData) :
    (∃ x, x ∈ (I.comap (Limits.pullback.snd (c ≫ u) g)).support) ↔
      (∃ x, x ∈ (I.comap (Limits.pullback.snd u g)).support) := by
  obtain ⟨q, hq1, hq2⟩ :
      ∃ q : Limits.pullback (c ≫ u) g ⟶ Limits.pullback u g,
        q ≫ Limits.pullback.fst u g = Limits.pullback.fst (c ≫ u) g ≫ c ∧
          q ≫ Limits.pullback.snd u g = Limits.pullback.snd (c ≫ u) g :=
    ⟨Limits.pullback.lift (Limits.pullback.fst (c ≫ u) g ≫ c)
        (Limits.pullback.snd (c ≫ u) g)
        (by rw [Category.assoc]; exact Limits.pullback.condition),
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
  have hA : IsPullback (Limits.pullback.fst (c ≫ u) g) q c (Limits.pullback.fst u g) := by
    refine IsPullback.of_bot ?_ hq1.symm (IsPullback.of_hasPullback u g)
    rw [hq2]
    exact IsPullback.of_hasPullback (c ≫ u) g
  have hqs : AlgebraicGeometry.Surjective q := by
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have hbase : ∀ x : ↥(Limits.pullback (c ≫ u) g),
      (Limits.pullback.snd (c ≫ u) g).base x =
        (Limits.pullback.snd u g).base (q.base x) := by
    intro x
    rw [← hq2]
    simp
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_support_comap] at hx
    refine ⟨q.base x, ?_⟩
    rw [mem_support_comap, ← hbase x]
    exact hx
  · rintro ⟨y, hy⟩
    rw [mem_support_comap] at hy
    obtain ⟨x, hx⟩ := hqs.surj y
    refine ⟨x, ?_⟩
    rw [mem_support_comap, hbase x, hx]
    exact hy

namespace IsPullbackSeq

theorem comp_strictPullback {W V Y : Scheme.{u}} {u : V ⟶ Y} {c : W ⟶ V}
    [AlgebraicGeometry.Surjective c]
    {s : BlowupSeq Y} {s' : BlowupSeq V} {t : BlowupSeq W}
    (h : IsPullbackSeq u s' s) (hc : IsStrictPullbackSeq c t s') :
    IsPullbackSeq (c ≫ u) t s := by
  unfold Hironaka.IsPullbackSeq at h ⊢
  unfold Hironaka.IsStrictPullbackSeq at hc
  obtain ⟨r, e, hr1, hr2, hr3, hr4, hefst, hestep, hecenter⟩ := h
  obtain ⟨hlen, σ, hzero, hstep, hcenter⟩ := hc
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s'.length := by
    intro i hi
    omega
  have hsq : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.structMap i) (s'.structMap i) c :=
    isPullback_structMap_of_isPullback_blowupMap c t s' t.length σ hzero hstep
  have hpaste : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (t.structMap i)
        (σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structMap (r i)))
        (c ≫ u) (s.structMap (r i)) := by
    intro i hi
    have hcomm : s'.structMap i ≫ u =
        ((e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structMap (r i))) ≫
          s.structMap (r i) := by
      rw [← hefst i (hle i hi), Category.assoc, Category.assoc, Limits.pullback.condition]
    exact (hsq i hi).flip.paste_vert
      (IsPullback.of_iso_pullback ⟨hcomm⟩ (e i (hle i hi)) (hefst i (hle i hi)) rfl)
  have hFfst : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((hpaste i hi).isoPullback).hom ≫
          Limits.pullback.fst (c ≫ u) (s.structMap (r i)) = t.structMap i :=
    fun i hi => (hpaste i hi).isoPullback_hom_fst
  have hFsnd : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((hpaste i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structMap (r i)) =
        σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.structMap (r i)) :=
    fun i hi => (hpaste i hi).isoPullback_hom_snd
  have hFsnd' : ∀ (i : ℕ) (hi : i ≤ t.length) {Z : Scheme.{u}} (k : s.obj (r i) ⟶ Z),
      ((hpaste i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structMap (r i)) ≫ k =
        σ i hi ≫ (e i (hle i hi)).hom ≫
          Limits.pullback.snd u (s.structMap (r i)) ≫ k := by
    intro i hi Z k
    rw [← Category.assoc, hFsnd, Category.assoc, Category.assoc]
  have hc1 : ∀ i < t.length, r i < s.length := by
    intro i hi
    exact hr1 i (by omega)
  have hc2 : ∀ (i j : ℕ), j ≤ t.length → i < j → r i < r j := by
    intro i j hj hij
    exact hr2 i j (by omega) hij
  have hc3 : r t.length = s.length := by
    rw [hlen]
    exact hr3
  have hc4 : ∀ i < s.length,
      (∃ x, x ∈ ((s.center i).comap
        (Limits.pullback.snd (c ≫ u) (s.structMap i))).support) ↔
        ∃ j < t.length, r j = i := by
    intro i hi
    refine (support_nonempty_iff u c (s.structMap i) (s.center i)).trans ?_
    refine (hr4 i hi).trans ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
  have hc6 : ∀ (i : ℕ) (hi : i < t.length) (hrr : r i ≤ r (i + 1)),
      t.blowupMap i ≫ ((hpaste i (Nat.le_of_lt hi)).isoPullback).hom =
        ((hpaste (i + 1) hi).isoPullback).hom ≫ s.pullbackMap (c ≫ u) hrr := by
    intro i hi hrr
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, BlowupSeq.pullbackMap_fst, hFfst]
      rw [t.blowupMap_eq_down]
      exact t.structMap_down _
    · simp only [Category.assoc, BlowupSeq.pullbackMap_snd, hFsnd, hFsnd']
      rw [← Category.assoc, ← (hstep i hi).w, Category.assoc,
        ← Category.assoc (s'.blowupMap i), hestep i (by omega) hrr, Category.assoc,
        BlowupSeq.pullbackMap_snd]
  have hc7 : ∀ (i : ℕ) (hi : i < t.length),
      t.center i = (s.center (r i)).comap
        (((hpaste i (Nat.le_of_lt hi)).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.structMap (r i))) := by
    intro i hi
    rw [hcenter i hi, hecenter i (by omega), hFsnd,
      ← Scheme.IdealSheafData.comap_comp]
  exact ⟨r, fun i hi => (hpaste i hi).isoPullback, hc1, hc2, hc3, hc4, hFfst, hc6, hc7⟩

end IsPullbackSeq

end Hironaka
