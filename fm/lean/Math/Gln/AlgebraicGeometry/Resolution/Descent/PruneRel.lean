import Mathlib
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

namespace BlowupSeq

private theorem nextStep_le_of_center_top_iff {X' X : Scheme.{u}} (t : BlowupSeq X')
    (s : BlowupSeq X) (hlen : t.length = s.length)
    (descentField1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.nextStep a ≤ s.nextStep a := by
  refine t.nextStep_le (s.le_nextStep a) ?_
  rcases s.nextStep_dichotomy a with hd | hd
  · by_cases hlt : s.nextStep a < s.length
    · exact Or.inl fun hc => hd ((descentField1 _ hlt).mp hc)
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem nextStep_congr {X' X : Scheme.{u}} (t : BlowupSeq X') (s : BlowupSeq X)
    (hlen : t.length = s.length)
    (descentField1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (a : ℕ) :
    t.nextStep a = s.nextStep a :=
  le_antisymm (nextStep_le_of_center_top_iff t s hlen descentField1 a)
    (nextStep_le_of_center_top_iff s t hlen.symm (fun i hi => (descentField1 i (by omega)).symm) a)

theorem retained_congr {X' X : Scheme.{u}} (t : BlowupSeq X') (s : BlowupSeq X)
    (hlen : t.length = s.length)
    (descentField1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) (j : ℕ) :
    t.retained j = s.retained j := by
  induction j with
  | zero =>
      rw [retained_zero, retained_zero]
      exact nextStep_congr t s hlen descentField1 0
  | succ j ih =>
      rw [retained_succ, retained_succ, ih]
      exact nextStep_congr t s hlen descentField1 _

private theorem prunedLength_le_of_center_top_iff {X' X : Scheme.{u}} (t : BlowupSeq X')
    (s : BlowupSeq X) (hlen : t.length = s.length)
    (descentField1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.prunedLength ≤ s.prunedLength := by
  by_contra hc
  push Not at hc
  have h1 : t.retained s.prunedLength < t.length := t.retained_lt_length hc
  have h2 : s.retained s.prunedLength = s.length := s.retained_prunedLength
  have h3 := retained_congr t s hlen descentField1 s.prunedLength
  omega

theorem prunedLength_congr {X' X : Scheme.{u}} (t : BlowupSeq X') (s : BlowupSeq X)
    (hlen : t.length = s.length)
    (descentField1 : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤)) :
    t.prunedLength = s.prunedLength :=
  le_antisymm (prunedLength_le_of_center_top_iff t s hlen descentField1)
    (prunedLength_le_of_center_top_iff s t hlen.symm (fun i hi => (descentField1 i (by omega)).symm))

private theorem down_eq_eqToHom {X : Scheme.{u}} (s : BlowupSeq X) {a b : ℕ} (h : a ≤ b)
    (h' : a = b) : s.down h = eqToHom (congrArg s.obj h'.symm) := by
  subst h'
  rw [s.down_self h, eqToHom_refl]

private theorem down_congr_eqToHom {X : Scheme.{u}} (s : BlowupSeq X) {a b a' b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    eqToHom (congrArg s.obj hb) ≫ s.down h' = s.down h ≫ eqToHom (congrArg s.obj ha) := by
  subst ha
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem eqToHom_structMap {X : Scheme.{u}} (s : BlowupSeq X) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg s.obj h) ≫ s.structMap b = s.structMap a := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

private theorem comap_eqToHom_center {X : Scheme.{u}} (s : BlowupSeq X) {a b : ℕ} (h : a = b) :
    (s.center b).comap (eqToHom (congrArg s.obj h)) = s.center a := by
  subst h
  simp

theorem prune_equiv_self {X : Scheme.{u}} (t : BlowupSeq X)
    (h : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) : t.prune.Equiv t := by
  have hnext : ∀ a : ℕ, t.nextStep a = a := by
    intro a
    refine le_antisymm (t.nextStep_le le_rfl ?_) (t.le_nextStep a)
    by_cases ha : a < t.length
    · exact Or.inl (h a ha)
    · exact Or.inr (by omega)
  have hret : ∀ j : ℕ, t.retained j = j := by
    intro j
    induction j with
    | zero => rw [t.retained_zero, hnext]
    | succ j ih => rw [t.retained_succ, hnext, ih]
  have hplen : t.prune.length = t.length := by
    have h2 := t.retained_prunedLength
    rw [hret] at h2
    exact h2
  have h1 : (eqToIso (congrArg t.obj (hret 0))).hom ≫ t.isoZero.hom = t.prune.isoZero.hom := by
    rw [t.prune_isoZero, t.prunedIsoZero_hom, t.structMap_def,
      t.down_eq_eqToHom _ (hret 0).symm]
    rfl
  have h2 : ∀ i : ℕ, i < t.prune.length →
      (eqToIso (congrArg t.obj (hret (i + 1)))).hom ≫ t.blowupMap i
        = t.prune.blowupMap i ≫ (eqToIso (congrArg t.obj (hret i))).hom := by
    intro i _
    rw [t.prune_blowupMap, t.blowupMap_eq_down]
    exact t.down_congr_eqToHom (hret i) (hret (i + 1)) _ _
  have h3 : ∀ i : ℕ, i < t.prune.length →
      (t.center i).comap (eqToIso (congrArg t.obj (hret i))).hom = t.prune.center i := by
    intro i _
    exact t.comap_eqToHom_center (hret i)
  unfold BlowupSeq.Equiv
  exact ⟨hplen, fun i _ => eqToIso (congrArg t.obj (hret i)), h1, h2, h3⟩

theorem prune_prune_equiv {X : Scheme.{u}} (t : BlowupSeq X) :
    t.prune.prune.Equiv t.prune :=
  t.prune.prune_equiv_self (fun _ hi => t.prune_center_ne_top hi)

end BlowupSeq

private theorem isPullback_eqToHom_right {P Y X Z X' Z' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hX : X = X') (hZ : Z = Z') {f' : X' ⟶ Z'}
    (hf : eqToHom hX ≫ f' = f ≫ eqToHom hZ) :
    IsPullback (fst ≫ eqToHom hX) snd f' (g ≫ eqToHom hZ) := by
  subst hX
  subst hZ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf ⊢
  rw [hf]
  exact h

private theorem center_eq_comap_comp_eqToHom {X' X : Scheme.{u}} (t : BlowupSeq X')
    (s : BlowupSeq X) {a b : ℕ} (hab : a = b) (f : t.obj a ⟶ s.obj a)
    (hf : t.center a = (s.center a).comap f) :
    t.center a = (s.center b).comap (f ≫ eqToHom (congrArg s.obj hab)) := by
  subst hab
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

theorem IsStrictPullbackSeq.prune {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : BlowupSeq X'} {s : BlowupSeq X}
    (h : IsStrictPullbackSeq g t s) :
    IsStrictPullbackSeq g t.prune s.prune := by
  have hiff : ∀ i : ℕ, i < s.length → (t.center i = ⊤ ↔ s.center i = ⊤) :=
    fun i hi => h.center_eq_top_iff i hi
  have hlen : t.length = s.length := h.length_eq
  have hret : ∀ j : ℕ, t.retained j = s.retained j := BlowupSeq.retained_congr t s hlen hiff
  have hplen : t.prunedLength = s.prunedLength := BlowupSeq.prunedLength_congr t s hlen hiff
  unfold IsStrictPullbackSeq at h ⊢
  obtain ⟨-, σ, hzero, hstep, descentField1⟩ := h
  have hstruct := isPullback_structMap_of_isPullback_blowupMap g t s t.length σ hzero hstep
  have hdown := isPullback_down_of_isPullback_blowupMap t s t.length σ hstep
  have h1 : (σ (t.retained 0) (t.retained_le_length (Nat.zero_le _)) ≫
        eqToHom (congrArg s.obj (hret 0))) ≫ s.prune.isoZero.hom
      = t.prune.isoZero.hom ≫ g := by
    rw [s.prune_isoZero, t.prune_isoZero, s.prunedIsoZero_hom, t.prunedIsoZero_hom,
      Category.assoc, BlowupSeq.eqToHom_structMap s (hret 0)]
    exact (hstruct (t.retained 0) (t.retained_le_length (Nat.zero_le _))).w
  have h2 : ∀ j : ℕ, ∀ hj : j < t.prune.length,
      IsPullback
        (σ (t.retained (j + 1)) (t.retained_le_length hj) ≫
          eqToHom (congrArg s.obj (hret (j + 1))))
        (t.prune.blowupMap j) (s.prune.blowupMap j)
        (σ (t.retained j) (t.retained_le_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.obj (hret j))) := by
    intro j hj
    rw [t.prune_blowupMap, s.prune_blowupMap]
    exact isPullback_eqToHom_right
      (hdown (t.retained j) (t.retained (j + 1)) (t.retained_monotone (Nat.le_succ j))
        (t.retained_le_length hj))
      (congrArg s.obj (hret (j + 1))) (congrArg s.obj (hret j))
      (BlowupSeq.down_congr_eqToHom s (hret j) (hret (j + 1))
        (t.retained_monotone (Nat.le_succ j)) (s.retained_monotone (Nat.le_succ j)))
  have h3 : ∀ j : ℕ, ∀ hj : j < t.prune.length,
      t.prune.center j = (s.prune.center j).comap
        (σ (t.retained j) (t.retained_le_length (le_of_lt hj)) ≫
          eqToHom (congrArg s.obj (hret j))) := by
    intro j hj
    exact center_eq_comap_comp_eqToHom t s (hret j)
      (σ (t.retained j) (t.retained_le_length (le_of_lt hj)))
      (descentField1 (t.retained j) (t.retained_lt_length hj))
  exact ⟨hplen, fun j hj => σ (t.retained j) (t.retained_le_length hj) ≫
    eqToHom (congrArg s.obj (hret j)), h1, h2, h3⟩

private theorem isStrictPullbackSeq_id_of_equiv {X : Scheme.{u}} {B B' : BlowupSeq X}
    (h : B.Equiv B') : IsStrictPullbackSeq (𝟙 X) B B' := by
  unfold BlowupSeq.Equiv at h
  unfold IsStrictPullbackSeq
  obtain ⟨hlen, e, hzero, hstep, descentField1⟩ := h
  refine ⟨hlen, fun i hi => (e i hi).hom, ?_, ?_, ?_⟩
  · rw [Category.comp_id]
    exact hzero
  · intro i hi
    exact IsPullback.of_horiz_isIso ⟨hstep i hi⟩
  · intro i hi
    exact (descentField1 i hi).symm

theorem BlowupSeq.Equiv.prune {X : Scheme.{u}} {t₁ t₂ : BlowupSeq X}
    (h : t₁.Equiv t₂) : t₁.prune.Equiv t₂.prune :=
  ((isStrictPullbackSeq_id_of_equiv h).prune).unique
    (isStrictPullbackSeq_id_of_equiv (BlowupSeq.equiv_refl t₂.prune))

end Hironaka
