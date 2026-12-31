import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.Prune
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem support_nonempty_iff_ne_top {A : Scheme.{u}} (I : A.IdealSheafData) :
    (∃ x, x ∈ I.support) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    rw [Scheme.IdealSheafData.support_top] at hx
    exact hx
  · intro hne
    by_contra hc
    push Not at hc
    exact hne ((Scheme.IdealSheafData.support_eq_bot_iff I).mp
      (SetLike.ext fun x => iff_of_false (hc x) (fun hmem => hmem)))

private theorem comap_iso_eq_top_iff {A B : Scheme.{u}} (e : A ≅ B) (J : B.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro hJ
    have h1 : (J.comap e.hom).comap e.inv = J := by
      rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← h1, hJ]
    simp
  · rintro rfl
    simp

namespace BlowupSeq

variable {X : Scheme.{u}}

theorem prune_structMap (s : BlowupSeq X) (j : ℕ) :
    s.prune.structMap j = s.structMap (s.retained j) := by
  have h0 : s.prune.isoZero.hom = s.structMap (s.retained 0) := s.prunedIsoZero_hom
  rw [structMap_def, prune_down, h0]
  exact s.structMap_down (s.retained_monotone (Nat.zero_le j))

theorem exists_retained_eq (s : BlowupSeq X) {i : ℕ} (hi : i < s.length)
    (h : s.center i ≠ ⊤) :
    ∃ j, j < s.prunedLength ∧ s.retained j = i := by
  have hex : ∃ n, i < s.retained n :=
    ⟨s.prunedLength, by rw [s.retained_prunedLength]; exact hi⟩
  obtain ⟨n, hn1, hn2, hn3⟩ :
      ∃ n, i < s.retained n ∧ (∀ m, m < n → ¬ (i < s.retained m)) ∧ n ≤ s.prunedLength :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_le (by rw [s.retained_prunedLength]; exact hi)⟩
  cases n with
  | zero => exact absurd (s.center_eq_top_of_lt_retained_zero hn1) h
  | succ m =>
      have hmi : s.retained m ≤ i := not_lt.mp (hn2 m (Nat.lt_succ_self m))
      refine ⟨m, by omega, ?_⟩
      rcases eq_or_lt_of_le hmi with heq | hlt
      · exact heq
      · exact absurd (s.center_eq_top_of_retained_lt hlt hn1) h

end BlowupSeq

namespace IsStrictPullbackSeq

theorem prune_isPullbackSeq {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {t : BlowupSeq X'} {s : BlowupSeq X}
    (h : IsStrictPullbackSeq φ t s) :
    IsPullbackSeq φ t.prune s := by
  obtain ⟨hlen, σ, hzero, hstep, descentField1⟩ := h
  have hstructPB : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.structMap i) (s.structMap i) φ :=
    isPullback_structMap_of_isPullback_blowupMap φ t s t.length σ hzero hstep
  have hdownPB : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t.length),
      IsPullback (σ b hb) (t.down hab) (s.down hab) (σ a (hab.trans hb)) :=
    isPullback_down_of_isPullback_blowupMap t s t.length σ hstep
  obtain ⟨e, he1, he2⟩ :
      ∃ e : ∀ i : ℕ, i ≤ t.prune.length →
          (t.prune.obj i ≅ Limits.pullback φ (s.structMap (t.retained i))),
        (∀ (i : ℕ) (hi : i ≤ t.prune.length),
            (e i hi).hom ≫ Limits.pullback.fst φ (s.structMap (t.retained i))
              = t.structMap (t.retained i)) ∧
        (∀ (i : ℕ) (hi : i ≤ t.prune.length),
            (e i hi).hom ≫ Limits.pullback.snd φ (s.structMap (t.retained i))
              = σ (t.retained i)
                  (t.retained_le_length (show i ≤ t.prunedLength from hi))) := by
    refine ⟨fun i hi => ((hstructPB (t.retained i)
        (t.retained_le_length (show i ≤ t.prunedLength from hi))).flip).isoPullback, ?_, ?_⟩
    · intro i hi
      exact ((hstructPB (t.retained i)
        (t.retained_le_length (show i ≤ t.prunedLength from hi))).flip).isoPullback_hom_fst
    · intro i hi
      exact ((hstructPB (t.retained i)
        (t.retained_le_length (show i ≤ t.prunedLength from hi))).flip).isoPullback_hom_snd
  refine ⟨t.retained, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := t.retained_lt_length hi
    omega
  · intro i j _ hij
    exact t.retained_strictMono hij
  · exact t.retained_prunedLength.trans hlen
  · intro i hi
    have hi' : i < t.length := by omega
    have hcomap : ((s.center i).comap (Limits.pullback.snd φ (s.structMap i))).comap
        (((hstructPB i hi'.le).flip).isoPullback.hom) = t.center i := by
      rw [← Scheme.IdealSheafData.comap_comp,
        ((hstructPB i hi'.le).flip).isoPullback_hom_snd]
      exact (descentField1 i hi').symm
    rw [support_nonempty_iff_ne_top]
    constructor
    · intro hne
      refine t.exists_retained_eq hi' ?_
      intro htop
      exact hne ((comap_iso_eq_top_iff _ _).mp (hcomap.trans htop))
    · rintro ⟨j, hj, rfl⟩
      intro htop
      refine t.center_ne_top_of_lt_prunedLength hj ?_
      rw [← hcomap, htop]
      simp
  · intro i hi
    rw [he1 i hi, t.prune_structMap]
  · intro i hi hr
    have hbi : t.retained (i + 1) ≤ t.length :=
      t.retained_le_length (show i + 1 ≤ t.prunedLength from hi)
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, he1, s.pullbackMap_fst, he1, t.prune_blowupMap i]
      exact t.structMap_down (t.retained_monotone (Nat.le_succ i))
    · rw [Category.assoc, Category.assoc, he2, s.pullbackMap_snd, ← Category.assoc, he2,
        t.prune_blowupMap i]
      exact (hdownPB (t.retained i) (t.retained (i + 1))
        (t.retained_monotone (Nat.le_succ i)) hbi).w.symm
  · intro i hi
    rw [he2 i hi.le]
    exact descentField1 (t.retained i) (t.retained_lt_length hi)

end IsStrictPullbackSeq

end Hironaka
