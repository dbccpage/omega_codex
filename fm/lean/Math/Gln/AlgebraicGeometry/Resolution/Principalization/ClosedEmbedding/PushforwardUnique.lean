import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.StrictTransformClosedImmersion
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure PushforwardData {S X : Scheme.{u}} (j : S ⟶ X) (BS : BlowupSeq S) (B : BlowupSeq X) where
  lengthEq : BS.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (BS.obj i ⟶ B.obj i)
  isClosedImmersion : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = BS.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.blowupMap i = BS.blowupMap i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = imageIdeal (σ i hi.le) (BS.center i)

private theorem ker_comp_eq_imageIdeal_ker {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = imageIdeal w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem comap_imageIdeal_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (imageIdeal f J).comap f = J := by
  rw [show imageIdeal f J = J.map f from map_eq_imageIdeal ..]
  exact comap_pushforward_of_isClosedImmersion f J

private theorem exists_blowupStep_iso {X : Scheme.{u}} (B B' : BlowupSeq X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.obj i ≅ B'.obj i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.obj (i + 1) ≅ B'.obj (i + 1),
      g.hom ≫ B'.blowupMap i = B.blowupMap i ≫ f.hom := by
  have hB := B.isBlowup_blowupMap i hi
  have hB' := B'.isBlowup_blowupMap i hi'
  have cB : IsEffectiveCartier ((B.center i).comap (B.blowupMap i)) := hB.1
  have cB' : IsEffectiveCartier ((B'.center i).comap (B'.blowupMap i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : IsEffectiveCartier ((B'.center i).comap (B.blowupMap i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact cB
  have c2 : IsEffectiveCartier ((B.center i).comap (B'.blowupMap i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact cB'
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.blowupMap i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.blowupMap i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.blowupMap i) cB).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.blowupMap i) cB').unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem center_comap_eq_of_pushforwardData {S X : Scheme.{u}} {j : S ⟶ X}
    {BS : BlowupSeq S} {B B' : BlowupSeq X}
    (d : PushforwardData j BS B) (d' : PushforwardData j BS B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.obj i ≅ B'.obj i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, imageIdeal_comp, comap_imageIdeal_of_isIso, d.center i hi]

namespace PushforwardData

theorem nonempty {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {BS : BlowupSeq S} {B : BlowupSeq X} (h : IsPushforwardSeq j BS B) :
    Nonempty (PushforwardData j BS B) := by
  obtain ⟨hlen, σ, hci, h0, hstep, hcent, hker⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact hstep i (by omega)
  · intro i hi
    exact hcent i (by omega)

theorem length_eq_length {S X : Scheme.{u}} {j : S ⟶ X}
    {BS : BlowupSeq S} {B B' : BlowupSeq X}
    (d : PushforwardData j BS B) (d' : PushforwardData j BS B') :
    B.length = B'.length :=
  d.lengthEq ▸ d'.lengthEq

theorem equiv {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {BS : BlowupSeq S} {B B' : BlowupSeq X}
    (d : PushforwardData j BS B) (d' : PushforwardData j BS B') :
    B.Equiv B' := by
  have hLL : B.length = B'.length := length_eq_length d d'
  have hSL : BS.length = B.length := d.lengthEq
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.obj i ≅ B'.obj i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.blowupMap i
              = B.blowupMap i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.obj (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.obj (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have hnB' : n < B'.length := by omega
        have hnS : n < BS.length := by omega
        have descentField1 : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          center_comap_eq_of_pushforwardData d d' n hnB hnB' (e n le_rfl)
            (hσ n le_rfl hnB.le hnB'.le)
        obtain ⟨g, hg⟩ := exists_blowupStep_iso B B' n hnB hnB' (e n le_rfl) descentField1
        refine ⟨fun i hi => if hin : i ≤ n then e i hin else
            eqToIso (congrArg B.obj (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.obj (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases hin : i ≤ n
          · simp only [dif_pos hin]
            exact hσ i hin h1 h2
          · have hie : i = n + 1 := by omega
            subst hie
            simp only [dif_neg hin, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have hBcen : (B'.center n).comap (d'.σ n hnB'.le) = BS.center n := by
              have := d'.isClosedImmersion n hnB'.le
              rw [d'.center n hnB', show imageIdeal (d'.σ n hnB'.le) (BS.center n)
                  = (BS.center n).map (d'.σ n hnB'.le) from map_eq_imageIdeal ..,
                comap_pushforward_of_isClosedImmersion]
            have hcart : IsEffectiveCartier
                ((B'.center n).comap (BS.blowupMap n ≫ d'.σ n hnB'.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hBcen]
              exact (BS.isBlowup_blowupMap n hnS).1
            have hstep : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.blowupMap n
                = BS.blowupMap n ≫ d'.σ n hnB'.le := by
              rw [Category.assoc, hg, ← Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le hnB'.le]
            exact ((B'.isBlowup_blowupMap n hnB').2 _
              (BS.blowupMap n ≫ d'.σ n hnB'.le) hcart).unique hstep (d'.square n hnB')
        · have hzz : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos hzz]
          exact h0
        · intro i hi
          by_cases hin : i + 1 ≤ n
          · have hin' : i ≤ n := Nat.le_of_succ_le hin
            simp only [dif_pos hin, dif_pos hin']
            exact hsq i hin
          · have hien : i = n := by omega
            have hile : i ≤ n := le_of_eq hien
            subst hien
            simp only [dif_neg hin, dif_pos hile, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨hLL, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact center_comap_eq_of_pushforwardData d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end PushforwardData

theorem IsPushforwardSeq.equiv_unique {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {BS : BlowupSeq S} {B B' : BlowupSeq X}
    (h : IsPushforwardSeq j BS B) (h' : IsPushforwardSeq j BS B') :
    B.Equiv B' := by
  obtain ⟨d⟩ := PushforwardData.nonempty j h
  obtain ⟨d'⟩ := PushforwardData.nonempty j h'
  exact d.equiv d'

end Hironaka
