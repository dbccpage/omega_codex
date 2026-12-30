import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem range_iso_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (g : Y ⟶ Z) :
    Set.range (e.hom ≫ g).base = Set.range g.base := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.hom.base x, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨e.inv.base y, ?_⟩
    show g.base (e.hom.base (e.inv.base y)) = g.base y
    rw [Scheme.inv_hom_apply]

private theorem comap_inv_eq {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem mem_support_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : ↥X)
    (hx : x ∈ J.support) : x ∈ I.support :=
  Scheme.IdealSheafData.support_antitone h hx

private theorem exists_subschemeι_base {X : Scheme.{u}} (I : X.IdealSheafData) (x : ↥X)
    (hx : x ∈ I.support) : ∃ z, I.subschemeι.base z = x := by
  have h := Scheme.IdealSheafData.range_subschemeι I
  have hmem : x ∈ Set.range ⇑I.subschemeι := by
    rw [h]
    exact hx
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

private theorem exists_pullbackFst_base_eq {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (x : ↥X)
    (hx : f.base x ∈ Set.range g.base) : ∃ z, (Limits.pullback.fst f g).base z = x := by
  have h := Scheme.Pullback.range_fst f g
  rw [Set.ext_iff] at h
  exact (h x).mpr hx

private theorem exists_preimage_of_isPullback {X' X S : Scheme.{u}} {g : X' ⟶ X} {s : S ⟶ X}
    {Q : Scheme.{u}} {p : Q ⟶ S} {q : Q ⟶ X'} (h : IsPullback p q s g) (x : ↥S)
    (hx : s.base x ∈ Set.range g.base) : ∃ y : ↥Q, p.base y = x := by
  have h1 : Set.range p.base = Set.range (Limits.pullback.fst s g).base := by
    rw [← h.isoPullback_hom_fst]
    exact range_iso_comp h.isoPullback _
  obtain ⟨z, hz⟩ := exists_pullbackFst_base_eq s g x hx
  have hmem : x ∈ Set.range p.base := by
    rw [h1]
    exact ⟨z, hz⟩
  exact hmem

def LiftCongruence : Prop :=
  ∀ (X Y S T : Scheme.{u}) (π : Y ⟶ X) (Z : X.IdealSheafData), IsBlowup π Z →
    ∀ f g : S ⟶ X, Z.comap f = Z.comap g →
      ∀ ρ : T ⟶ S, IsBlowup ρ (Z.comap f) →
        ∀ f' g' : T ⟶ Y, f' ≫ π = ρ ≫ f → g' ≫ π = ρ ≫ g →
          ∀ a : S.IdealSheafData, a.subschemeι ≫ f = a.subschemeι ≫ g →
            ∀ c : T.IdealSheafData,
              exceptionalIdeal ρ (Z.comap f) * c = a.comap ρ →
              c.subschemeι ≫ f' = c.subschemeι ≫ g'

variable {V P : Scheme.{u}}

structure ComparisonStage (C : BlowupSeq V) (B₁ B₂ : BlowupSeq P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.obj i ⟶ B₁.obj i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.obj i ⟶ B₂.obj i))
    (a : ∀ i : ℕ, (C.obj i).IdealSheafData) (i : ℕ) where
  iso : B₁.obj i ≅ B₂.obj i
  compat : ∀ hi : i ≤ L,
    (a i).subschemeι ≫ σ₁ i hi = (a i).subschemeι ≫ σ₂ i hi ≫ iso.inv

structure ComparisonData (f g : V ⟶ P) (C : BlowupSeq V) (B₁ B₂ : BlowupSeq P) (L : ℕ)
    (σ₁ : ∀ i : ℕ, i ≤ L → (C.obj i ⟶ B₁.obj i))
    (σ₂ : ∀ i : ℕ, i ≤ L → (C.obj i ⟶ B₂.obj i))
    (a : ∀ i : ℕ, (C.obj i).IdealSheafData) : Prop where
  zero_ideal :
    (a 0).subschemeι ≫ C.isoZero.hom ≫ f = (a 0).subschemeι ≫ C.isoZero.hom ≫ g
  isBlowup_B₁ : ∀ i : ℕ, i < L → IsBlowup (B₁.blowupMap i) (B₁.center i)
  isBlowup_B₂ : ∀ i : ℕ, i < L → IsBlowup (B₂.blowupMap i) (B₂.center i)
  isBlowup_C : ∀ i : ℕ, i < L → IsBlowup (C.blowupMap i) (C.center i)
  ideal_succ : ∀ i : ℕ, i < L →
    exceptionalIdeal (C.blowupMap i) (C.center i) * a (i + 1) = (a i).comap (C.blowupMap i)
  ideal_le_center : ∀ i : ℕ, i < L → a i ≤ C.center i
  center_C₁ : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₁.center i).comap (σ₁ i hi.le)
  center_C₂ : ∀ i : ℕ, ∀ hi : i < L, C.center i = (B₂.center i).comap (σ₂ i hi.le)
  cover₁ : ∀ i : ℕ, i < L → ∀ x ∈ (B₁.center i).support,
    (B₁.structMap i).base x ∈ Set.range f.base
  cover₂ : ∀ i : ℕ, i < L → ∀ x ∈ (B₂.center i).support,
    (B₂.structMap i).base x ∈ Set.range g.base
  lifting : LiftCongruence.{u}
  determined₁ : ∀ i : ℕ, i < L → ∀ J : (B₁.obj i).IdealSheafData,
    (B₁.center i).support ≤ J.support → J ≤ B₁.center i
  determined₂ : ∀ i : ℕ, i < L → ∀ J : (B₂.obj i).IdealSheafData,
    (B₂.center i).support ≤ J.support → J ≤ B₂.center i
  pullback₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₁ (i + 1) hi) (C.blowupMap i) (B₁.blowupMap i) (σ₁ i hi.le)
  pullback₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (σ₂ (i + 1) hi) (C.blowupMap i) (B₂.blowupMap i) (σ₂ i hi.le)
  zero₁ : σ₁ 0 (Nat.zero_le _) ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f
  zero₂ : σ₂ 0 (Nat.zero_le _) ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g

variable {f g : V ⟶ P} {C : BlowupSeq V} {B₁ B₂ : BlowupSeq P} {L : ℕ}
  {σ₁ : ∀ i : ℕ, i ≤ L → (C.obj i ⟶ B₁.obj i)}
  {σ₂ : ∀ i : ℕ, i ≤ L → (C.obj i ⟶ B₂.obj i)}
  {a : ∀ i : ℕ, (C.obj i).IdealSheafData}

theorem ComparisonData.exists_preimage₁ (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₁.obj i)) (hx : x ∈ (B₁.center i).support) :
    ∃ y : ↥(C.obj i), (σ₁ i hi.le).base y = x := by
  have hsq : IsPullback (σ₁ i hi.le) (C.structMap i) (B₁.structMap i) f :=
    isPullback_structMap_of_isPullback_blowupMap f C B₁ L σ₁ hd.zero₁ hd.pullback₁ i hi.le
  exact exists_preimage_of_isPullback hsq x (hd.cover₁ i hi x hx)

theorem ComparisonData.exists_preimage₂ (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    (i : ℕ) (hi : i < L) (x : ↥(B₂.obj i)) (hx : x ∈ (B₂.center i).support) :
    ∃ y : ↥(C.obj i), (σ₂ i hi.le).base y = x := by
  have hsq : IsPullback (σ₂ i hi.le) (C.structMap i) (B₂.structMap i) g :=
    isPullback_structMap_of_isPullback_blowupMap g C B₂ L σ₂ hd.zero₂ hd.pullback₂ i hi.le
  exact exists_preimage_of_isPullback hsq x (hd.cover₂ i hi x hx)

theorem comparisonStageZero_compat (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ hi : (0 : ℕ) ≤ L,
      (a 0).subschemeι ≫ σ₁ 0 hi =
        (a 0).subschemeι ≫ σ₂ 0 hi ≫ (B₁.isoZero ≪≫ B₂.isoZero.symm).inv := by
  intro hi
  have h1 : σ₁ 0 hi ≫ B₁.isoZero.hom = C.isoZero.hom ≫ f := hd.zero₁
  have h2 : σ₂ 0 hi ≫ B₂.isoZero.hom = C.isoZero.hom ≫ g := hd.zero₂
  have h0 := hd.zero_ideal
  rw [← cancel_mono B₁.isoZero.hom]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, Iso.inv_hom_id, Category.comp_id]
  rw [h1, h2]
  exact h0

def comparisonStageZero (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a) :
    ComparisonStage C B₁ B₂ L σ₁ σ₂ a 0 where
  iso := B₁.isoZero ≪≫ B₂.isoZero.symm
  compat := comparisonStageZero_compat hd

theorem comparisonStageZero_iso_hom (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a) :
    (comparisonStageZero hd).iso.hom ≫ B₂.isoZero.hom = B₁.isoZero.hom := by
  show (B₁.isoZero ≪≫ B₂.isoZero.symm).hom ≫ B₂.isoZero.hom = B₁.isoZero.hom
  simp

theorem ComparisonStage.center_comap_eq (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : ComparisonStage C B₁ B₂ L σ₁ σ₂ a i) :
    (B₂.center i).comap st.iso.hom = B₁.center i := by
  have hkey : ∀ y : ↥(C.obj i), y ∈ (C.center i).support →
      (σ₁ i hi.le).base y = st.iso.inv.base ((σ₂ i hi.le).base y) := by
    intro y hy
    have hy2 : y ∈ (a i).support := mem_support_of_le (hd.ideal_le_center i hi) y hy
    obtain ⟨z, hz⟩ := exists_subschemeι_base (a i) y hy2
    have e1 : ((a i).subschemeι ≫ σ₁ i hi.le).base z
        = ((a i).subschemeι ≫ σ₂ i hi.le ≫ st.iso.inv).base z := by
      rw [st.compat hi.le]
    have e2 : (σ₁ i hi.le).base ((a i).subschemeι.base z)
        = st.iso.inv.base ((σ₂ i hi.le).base ((a i).subschemeι.base z)) := e1
    rw [hz] at e2
    exact e2
  have h1 : (B₁.center i).support ≤ ((B₂.center i).comap st.iso.hom).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.exists_preimage₁ i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.center_C₁ i hi, Scheme.IdealSheafData.mem_support_comap, hy]
      exact hx
    have hy2 : (σ₂ i hi.le).base y ∈ (B₂.center i).support := by
      have := hyc
      rw [hd.center_C₂ i hi, Scheme.IdealSheafData.mem_support_comap] at this
      exact this
    rw [Scheme.IdealSheafData.mem_support_comap]
    have hx' : x = st.iso.inv.base ((σ₂ i hi.le).base y) := by
      rw [← hy]
      exact hkey y hyc
    rw [hx', Scheme.inv_hom_apply]
    exact hy2
  have h2 : (B₂.center i).support ≤ ((B₁.center i).comap st.iso.inv).support := by
    intro x hx
    obtain ⟨y, hy⟩ := hd.exists_preimage₂ i hi x hx
    have hyc : y ∈ (C.center i).support := by
      rw [hd.center_C₂ i hi, Scheme.IdealSheafData.mem_support_comap, hy]
      exact hx
    have hy1 : (σ₁ i hi.le).base y ∈ (B₁.center i).support := by
      have := hyc
      rw [hd.center_C₁ i hi, Scheme.IdealSheafData.mem_support_comap] at this
      exact this
    rw [Scheme.IdealSheafData.mem_support_comap, ← hy, ← hkey y hyc]
    exact hy1
  have hle1 : (B₂.center i).comap st.iso.hom ≤ B₁.center i :=
    hd.determined₁ i hi _ h1
  have hle2 : (B₁.center i).comap st.iso.inv ≤ B₂.center i :=
    hd.determined₂ i hi _ h2
  have hle3 : B₁.center i ≤ (B₂.center i).comap st.iso.hom := by
    have hmono : ((B₁.center i).comap st.iso.inv).comap st.iso.hom
        ≤ (B₂.center i).comap st.iso.hom :=
      Scheme.IdealSheafData.comap_mono st.iso.hom hle2
    rwa [← Scheme.IdealSheafData.comap_comp, st.iso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
  exact le_antisymm hle1 hle3

theorem ComparisonStage.exists_isoSucc (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : ComparisonStage C B₁ B₂ L σ₁ σ₂ a i) :
    ∃ e : B₁.obj (i + 1) ≅ B₂.obj (i + 1),
      e.hom ≫ B₂.blowupMap i ≫ st.iso.inv = B₁.blowupMap i := by
  have h2 : IsBlowup (B₂.blowupMap i ≫ st.iso.symm.hom)
      ((B₂.center i).comap st.iso.symm.inv) :=
    (hd.isBlowup_B₂ i hi).of_isoBase st.iso.symm
  rw [Iso.symm_hom, Iso.symm_inv, ComparisonStage.center_comap_eq hd hi st] at h2
  exact (hd.isBlowup_B₁ i hi).exists_iso h2

theorem ComparisonStage.square_comm {i : ℕ} (st : ComparisonStage C B₁ B₂ L σ₁ σ₂ a i)
    (e : B₁.obj (i + 1) ≅ B₂.obj (i + 1))
    (he : e.hom ≫ B₂.blowupMap i ≫ st.iso.inv = B₁.blowupMap i) :
    e.hom ≫ B₂.blowupMap i = B₁.blowupMap i ≫ st.iso.hom := by
  rw [← he]
  simp

def ComparisonStage.isoSucc (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : ComparisonStage C B₁ B₂ L σ₁ σ₂ a i) :
    B₁.obj (i + 1) ≅ B₂.obj (i + 1) :=
  (ComparisonStage.exists_isoSucc hd hi st).choose

theorem ComparisonStage.isoSucc_spec (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : ComparisonStage C B₁ B₂ L σ₁ σ₂ a i) :
    (ComparisonStage.isoSucc hd hi st).hom ≫ B₂.blowupMap i ≫ st.iso.inv = B₁.blowupMap i :=
  (ComparisonStage.exists_isoSucc hd hi st).choose_spec

theorem ComparisonStage.succ_compat (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : ComparisonStage C B₁ B₂ L σ₁ σ₂ a i) :
    ∀ hj : i + 1 ≤ L,
      (a (i + 1)).subschemeι ≫ σ₁ (i + 1) hj =
        (a (i + 1)).subschemeι ≫ σ₂ (i + 1) hj ≫ (ComparisonStage.isoSucc hd hi st).inv := by
  intro hj
  have hcen1 : C.center i = (B₁.center i).comap (σ₁ i hi.le) := hd.center_C₁ i hi
  have hinv : (B₁.center i).comap st.iso.inv = B₂.center i := by
    have h := ComparisonStage.center_comap_eq hd hi st
    rw [← h, comap_inv_eq]
  have hcen2 : (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) = C.center i := by
    rw [Scheme.IdealSheafData.comap_comp, hinv, ← hd.center_C₂ i hi]
  have hZeq : (B₁.center i).comap (σ₁ i hi.le)
      = (B₁.center i).comap (σ₂ i hi.le ≫ st.iso.inv) := by
    rw [← hcen1, hcen2]
  have hρ : IsBlowup (C.blowupMap i) ((B₁.center i).comap (σ₁ i hi.le)) := by
    rw [← hcen1]
    exact hd.isBlowup_C i hi
  have hf' : σ₁ (i + 1) hj ≫ B₁.blowupMap i = C.blowupMap i ≫ σ₁ i hi.le :=
    (hd.pullback₁ i hi).w
  have hspec := ComparisonStage.isoSucc_spec hd hi st
  have hw2 : σ₂ (i + 1) hj ≫ B₂.blowupMap i = C.blowupMap i ≫ σ₂ i hi.le :=
    (hd.pullback₂ i hi).w
  have hg' : (σ₂ (i + 1) hj ≫ (ComparisonStage.isoSucc hd hi st).inv) ≫ B₁.blowupMap i
      = C.blowupMap i ≫ σ₂ i hi.le ≫ st.iso.inv := by
    calc (σ₂ (i + 1) hj ≫ (ComparisonStage.isoSucc hd hi st).inv) ≫ B₁.blowupMap i
        = σ₂ (i + 1) hj ≫ (ComparisonStage.isoSucc hd hi st).inv ≫ B₁.blowupMap i := by
          rw [Category.assoc]
      _ = σ₂ (i + 1) hj ≫ B₂.blowupMap i ≫ st.iso.inv := by
          rw [← hspec]
          simp
      _ = (σ₂ (i + 1) hj ≫ B₂.blowupMap i) ≫ st.iso.inv := by rw [Category.assoc]
      _ = C.blowupMap i ≫ σ₂ i hi.le ≫ st.iso.inv := by rw [hw2, Category.assoc]
  have hc : exceptionalIdeal (C.blowupMap i) ((B₁.center i).comap (σ₁ i hi.le)) * a (i + 1)
      = (a i).comap (C.blowupMap i) := by
    rw [← hcen1]
    exact hd.ideal_succ i hi
  exact hd.lifting (B₁.obj i) (B₁.obj (i + 1)) (C.obj i) (C.obj (i + 1)) (B₁.blowupMap i)
    (B₁.center i) (hd.isBlowup_B₁ i hi) (σ₁ i hi.le) (σ₂ i hi.le ≫ st.iso.inv) hZeq
    (C.blowupMap i) hρ (σ₁ (i + 1) hj)
    (σ₂ (i + 1) hj ≫ (ComparisonStage.isoSucc hd hi st).inv) hf' hg' (a i) (st.compat hi.le)
    (a (i + 1)) hc

def ComparisonStage.succ (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a)
    {i : ℕ} (hi : i < L) (st : ComparisonStage C B₁ B₂ L σ₁ σ₂ a i) :
    ComparisonStage C B₁ B₂ L σ₁ σ₂ a (i + 1) where
  iso := ComparisonStage.isoSucc hd hi st
  compat := ComparisonStage.succ_compat hd hi st

private def compStage (hd : ComparisonData f g C B₁ B₂ L σ₁ σ₂ a) :
    ∀ i : ℕ, i ≤ L → ComparisonStage C B₁ B₂ L σ₁ σ₂ a i
  | 0, _ => comparisonStageZero hd
  | (i + 1), h =>
      ComparisonStage.succ hd (Nat.lt_of_succ_le h) (compStage hd i (Nat.le_of_succ_le h))

theorem BlowupSeq.equiv_of_isStrictPullbackSeq_common (B B' : BlowupSeq P)
    {φ ψ : V ⟶ P} {D : BlowupSeq V}
    (hlift : LiftCongruence.{u})
    (h₁ : IsStrictPullbackSeq φ D B) (h₂ : IsStrictPullbackSeq ψ D B')
    (hcov₁ : ∀ i : ℕ, i < B.length → ∀ x ∈ (B.center i).support,
      (B.structMap i).base x ∈ Set.range φ.base)
    (hcov₂ : ∀ i : ℕ, i < B'.length → ∀ x ∈ (B'.center i).support,
      (B'.structMap i).base x ∈ Set.range ψ.base)
    (hdet₁ : ∀ i : ℕ, i < B.length → ∀ J : (B.obj i).IdealSheafData,
      (B.center i).support ≤ J.support → J ≤ B.center i)
    (hdet₂ : ∀ i : ℕ, i < B'.length → ∀ J : (B'.obj i).IdealSheafData,
      (B'.center i).support ≤ J.support → J ≤ B'.center i)
    (b : ∀ i : ℕ, (D.obj i).IdealSheafData)
    (hzero : (b 0).subschemeι ≫ D.isoZero.hom ≫ φ = (b 0).subschemeι ≫ D.isoZero.hom ≫ ψ)
    (hsucc : ∀ i : ℕ, i < D.length →
      exceptionalIdeal (D.blowupMap i) (D.center i) * b (i + 1) = (b i).comap (D.blowupMap i))
    (hle : ∀ i : ℕ, i < D.length → b i ≤ D.center i) :
    B.Equiv B' := by
  unfold IsStrictPullbackSeq at h₁ h₂
  obtain ⟨hlen1, s₁, hz1, hpb1, hc1⟩ := h₁
  obtain ⟨hlen2, s₂, hz2, hpb2, hc2⟩ := h₂
  have hd : ComparisonData φ ψ D B B' D.length s₁ s₂ b :=
    { zero_ideal := hzero
      isBlowup_B₁ := fun i hi => B.isBlowup_blowupMap i (by rw [← hlen1]; exact hi)
      isBlowup_B₂ := fun i hi => B'.isBlowup_blowupMap i (by rw [← hlen2]; exact hi)
      isBlowup_C := fun i hi => D.isBlowup_blowupMap i hi
      ideal_succ := hsucc
      ideal_le_center := hle
      center_C₁ := fun i hi => hc1 i hi
      center_C₂ := fun i hi => hc2 i hi
      cover₁ := fun i hi => hcov₁ i (by rw [← hlen1]; exact hi)
      cover₂ := fun i hi => hcov₂ i (by rw [← hlen2]; exact hi)
      lifting := hlift
      determined₁ := fun i hi => hdet₁ i (by rw [← hlen1]; exact hi)
      determined₂ := fun i hi => hdet₂ i (by rw [← hlen2]; exact hi)
      pullback₁ := hpb1
      pullback₂ := hpb2
      zero₁ := hz1
      zero₂ := hz2 }
  unfold BlowupSeq.Equiv
  refine ⟨hlen1.symm.trans hlen2,
    fun i hi => (compStage hd i (le_of_le_of_eq hi hlen1.symm)).iso, ?_, ?_, ?_⟩
  · exact comparisonStageZero_iso_hom hd
  · intro i hi
    have hiD : i < D.length := by rw [hlen1]; exact hi
    exact ComparisonStage.square_comm (compStage hd i hiD.le)
      (ComparisonStage.isoSucc hd hiD (compStage hd i hiD.le))
      (ComparisonStage.isoSucc_spec hd hiD (compStage hd i hiD.le))
  · intro i hi
    have hiD : i < D.length := by rw [hlen1]; exact hi
    exact ComparisonStage.center_comap_eq hd hiD (compStage hd i hiD.le)

end Hironaka

end
