import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Descent.FlatDescentIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

variable {W Y : Scheme.{u}}

private theorem flat_of_isPullback {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Flat h) : AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq.flip hh

private theorem surjective_of_isPullback {X₁ X₂ X₃ X₄ : Scheme.{u}} {p : X₁ ⟶ X₂} {q : X₁ ⟶ X₃}
    {f : X₂ ⟶ X₄} {h : X₃ ⟶ X₄} (sq : IsPullback p q f h)
    (hh : AlgebraicGeometry.Surjective h) : AlgebraicGeometry.Surjective p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) sq.flip hh

theorem flat_and_surjective_of_pullbackSquares (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] (t : BlowupSeq W) (s : BlowupSeq Y) (L : ℕ)
    (γ : ∀ i : ℕ, i ≤ L → (t.obj i ⟶ s.obj i))
    (hzero : γ 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g)
    (hsq : ∀ i : ℕ, ∀ hi : i < L,
      IsPullback (γ (i + 1) hi) (t.blowupMap i) (s.blowupMap i) (γ i hi.le)) :
    ∀ i : ℕ, ∀ hi : i ≤ L,
      AlgebraicGeometry.Flat (γ i hi) ∧ AlgebraicGeometry.Surjective (γ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have sq0 : IsPullback (γ 0 hi) t.isoZero.hom s.isoZero.hom g :=
      (IsPullback.of_horiz_isIso (CommSq.mk hzero.symm)).flip
    exact ⟨flat_of_isPullback sq0 inferInstance, surjective_of_isPullback sq0 inferInstance⟩
  | succ n ih =>
    intro hi
    have hn : n < L := hi
    obtain ⟨hf, hs⟩ := ih hn.le
    exact ⟨flat_of_isPullback (hsq n hn) hf, surjective_of_isPullback (hsq n hn) hs⟩

structure DescentStage (t₁ t₂ : BlowupSeq W) (s₁ s₂ : BlowupSeq Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)) (i : ℕ) where
  iso : s₁.obj i ≅ s₂.obj i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi

structure DescentData (g : W ⟶ Y) (t₁ t₂ : BlowupSeq W) (s₁ s₂ : BlowupSeq Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)) : Prop where
  isBlowup_s₁ : ∀ i : ℕ, i < L → IsBlowup (s₁.blowupMap i) (s₁.center i)
  isBlowup_s₂ : ∀ i : ℕ, i < L → IsBlowup (s₂.blowupMap i) (s₂.center i)
  center_t₁ : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  center_t₂ : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  flat_γ₁ : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  pullback_γ₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.blowupMap i) (s₁.blowupMap i) (γ₁ i hi.le)
  pullback_γ₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.blowupMap i) (s₂.blowupMap i) (γ₂ i hi.le)
  zero_γ₁ : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  zero_γ₂ : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  surjective_γ₁ : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  isBlowup_t₁ : ∀ i : ℕ, i < L → IsBlowup (t₁.blowupMap i) (t₁.center i)
  center_φ : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  zero_φ : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  step_φ : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.blowupMap i = t₁.blowupMap i ≫ (φ i hi.le).hom

theorem descentStageZero_compat {g : W ⟶ Y} {t₁ t₂ : BlowupSeq W} {s₁ s₂ : BlowupSeq Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)}
    (hd : DescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    ∀ hi : (0 : ℕ) ≤ L,
      γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom = (φ 0 hi).hom ≫ γ₂ 0 hi := by
  intro hi
  have h1 : γ₁ 0 hi ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g := hd.zero_γ₁
  have h2 : γ₂ 0 hi ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g := hd.zero_γ₂
  have h3 : (φ 0 hi).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom := hd.zero_φ
  have key : (γ₁ 0 hi ≫ (s₁.isoZero ≪≫ s₂.isoZero.symm).hom) ≫ s₂.isoZero.hom
      = ((φ 0 hi).hom ≫ γ₂ 0 hi) ≫ s₂.isoZero.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, h2, ← Category.assoc, h3]
  exact (cancel_mono s₂.isoZero.hom).mp key

def descentStageZero {g : W ⟶ Y} {t₁ t₂ : BlowupSeq W} {s₁ s₂ : BlowupSeq Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)}
    (hd : DescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) :
    DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ 0 where
  iso := s₁.isoZero ≪≫ s₂.isoZero.symm
  compat := descentStageZero_compat hd

theorem DescentStage.center_comap_eq {g : W ⟶ Y} {t₁ t₂ : BlowupSeq W} {s₁ s₂ : BlowupSeq Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)}
    (hd : DescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    (s₂.center i).comap st.iso.hom = s₁.center i := by
  have := hd.flat_γ₁ i hi.le
  have := hd.surjective_γ₁ i hi.le
  refine FlatDescent.eq_of_comap_eq (γ₁ i hi.le) _ _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, st.compat hi.le, Scheme.IdealSheafData.comap_comp,
    ← hd.center_t₂ i hi, hd.center_φ i hi]
  exact hd.center_t₁ i hi

theorem DescentStage.exists_isoSucc {g : W ⟶ Y} {t₁ t₂ : BlowupSeq W} {s₁ s₂ : BlowupSeq Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)}
    (hd : DescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) {i : ℕ} (hi : i < L)
    (st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i) :
    ∃ e : s₁.obj (i + 1) ≅ s₂.obj (i + 1),
      e.hom ≫ s₂.blowupMap i ≫ st.iso.inv = s₁.blowupMap i := by
  have h2 := (hd.isBlowup_s₂ i hi).of_isoBase st.iso.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rw [DescentStage.center_comap_eq hd hi st] at h2
  exact (hd.isBlowup_s₁ i hi).exists_iso h2

theorem DescentStage.square_comm {t₁ t₂ : BlowupSeq W} {s₁ s₂ : BlowupSeq Y}
    {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)}
    {i : ℕ} (st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ i)
    (e : s₁.obj (i + 1) ≅ s₂.obj (i + 1))
    (he : e.hom ≫ s₂.blowupMap i ≫ st.iso.inv = s₁.blowupMap i) :
    e.hom ≫ s₂.blowupMap i = s₁.blowupMap i ≫ st.iso.hom := by
  rw [← he]
  simp

private def zeroFam {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x

private theorem zeroFam_zero {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    zeroFam x 0 hi = x := rfl

private def extendFam {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x

private theorem extendFam_of_le {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : extendFam N e x i hi = e i h := dif_pos h

private theorem extendFam_succ {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    extendFam N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)

private theorem descend_aux {g : W ⟶ Y} {t₁ t₂ : BlowupSeq W} {s₁ s₂ : BlowupSeq Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.obj i ⟶ s₁.obj i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.obj i ⟶ s₂.obj i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.obj i ≅ t₂.obj i)}
    (hd : DescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.obj i ≅ s₂.obj i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.blowupMap i = s₁.blowupMap i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨zeroFam (A := fun i : ℕ => s₁.obj i) (B := fun i : ℕ => s₂.obj i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [zeroFam_zero]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [zeroFam_zero]
      exact descentStageZero_compat hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have hNL : N < L := hN
    obtain ⟨e, h0, hsqe, hc⟩ := ih hNL.le
    have hstN : γ₁ N hNL.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N hNL.le).hom ≫ γ₂ N hNL.le := hc N (Nat.le_refl N)
    let st : DescentStage t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => hstN }
    obtain ⟨x, hx⟩ := DescentStage.exists_isoSucc hd hNL st
    have hxsq : x.hom ≫ s₂.blowupMap N = s₁.blowupMap N ≫ (e N (Nat.le_refl N)).hom :=
      DescentStage.square_comm st x hx
    refine ⟨extendFam (A := fun i : ℕ => s₁.obj i) (B := fun i : ℕ => s₂.obj i) N e x,
      ?_, ?_, ?_⟩
    · rw [extendFam_of_le N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [extendFam_of_le N e x (Nat.succ_le_of_lt h), extendFam_of_le N e x h.le]
        exact hsqe i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [extendFam_succ, extendFam_of_le _ _ _ (Nat.le_refl _)]
        exact hxsq
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have hiN : i ≤ N := Nat.lt_succ_iff.mp h
        rw [extendFam_of_le N e x hiN]
        exact hc i hiN
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [extendFam_succ]
        have ha : (γ₁ (N + 1) hNL ≫ x.hom) ≫ s₂.blowupMap N
            = t₁.blowupMap N ≫ (φ N hNL.le).hom ≫ γ₂ N hNL.le := by
          rw [Category.assoc, hxsq, ← Category.assoc, (hd.pullback_γ₁ N hNL).w,
            Category.assoc, hstN]
        have hb : ((φ (N + 1) hNL).hom ≫ γ₂ (N + 1) hNL) ≫ s₂.blowupMap N
            = t₁.blowupMap N ≫ (φ N hNL.le).hom ≫ γ₂ N hNL.le := by
          rw [Category.assoc, (hd.pullback_γ₂ N hNL).w, ← Category.assoc,
            hd.step_φ N hNL, Category.assoc]
        have hide : (s₂.center N).comap
            (t₁.blowupMap N ≫ (φ N hNL.le).hom ≫ γ₂ N hNL.le)
            = (t₁.center N).comap (t₁.blowupMap N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.center_t₂ N hNL, hd.center_φ N hNL]
        have hcart : IsEffectiveCartier ((s₂.center N).comap
            (t₁.blowupMap N ≫ (φ N hNL.le).hom ≫ γ₂ N hNL.le)) := by
          rw [hide]
          exact (hd.isBlowup_t₁ N hNL).1
        exact (hd.isBlowup_s₂ N hNL).hom_ext hcart ha hb

theorem IsStrictPullbackSeq.descend {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : BlowupSeq W} {s₁ s₂ : BlowupSeq Y}
    (h₁ : IsStrictPullbackSeq g t₁ s₁) (h₂ : IsStrictPullbackSeq g t₂ s₂)
    (he : t₁.Equiv t₂) : s₁.Equiv s₂ := by
  obtain ⟨hlen₁, σ₁, hσ₁0, hσ₁sq, hσ₁c⟩ := h₁
  obtain ⟨hlen₂, σ₂, hσ₂0, hσ₂sq, hσ₂c⟩ := h₂
  obtain ⟨hlent, φ, hφ0, hφstep, hφc⟩ := he
  have hfs := flat_and_surjective_of_pullbackSquares g t₁ s₁ t₁.length σ₁ hσ₁0 hσ₁sq
  have hd : DescentData g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi hlent)) φ := by
    refine ⟨fun i hi => s₁.isBlowup_blowupMap i (by omega),
      fun i hi => s₂.isBlowup_blowupMap i (by omega),
      hσ₁c, fun i hi => hσ₂c i (by omega),
      fun i hi => (hfs i hi).1, hσ₁sq, fun i hi => hσ₂sq i (by omega),
      hσ₁0, hσ₂0, fun i hi => (hfs i hi).2,
      fun i hi => t₁.isBlowup_blowupMap i hi, hφc, hφ0, hφstep⟩
  obtain ⟨e, h0, hsqe, hc⟩ := descend_aux hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact hsqe i (by omega)
  · intro i hi
    have hiT : i < t₁.length := by omega
    exact DescentStage.center_comap_eq hd hiT
      { iso := e i hiT.le, compat := fun _ => hc i hiT.le }

end Hironaka

end
