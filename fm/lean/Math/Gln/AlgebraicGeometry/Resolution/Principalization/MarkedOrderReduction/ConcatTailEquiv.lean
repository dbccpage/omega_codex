import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Resolution.SeqEquiv
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace BlowupData

private noncomputable def tailIsoUpper {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (s.concat t₁).obj i ≅ (s.concat t₂).obj i :=
  eqToIso (concat_obj_eq_upper s t₁ hj hij) ≪≫ e j hjl ≪≫
    (eqToIso (concat_obj_eq_upper s t₂ hj hij)).symm

private theorem tailIsoUpper_hom {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (tailIsoUpper s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (concat_obj_eq_upper s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (concat_obj_eq_upper s t₂ hj hij).symm := rfl

private theorem tailIsoUpper_congr {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (hjl' : j' ≤ t₁.length) :
    tailIsoUpper s t₁ t₂ e j i hij hj hjl = tailIsoUpper s t₁ t₂ e j' i hij' hj' hjl' := by
  subst h
  rfl

private noncomputable def tailIso {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (hi : i ≤ s.length + t₁.length) :
    (s.concat t₁).obj i ≅ (s.concat t₂).obj i :=
  if h : i ≤ s.length then
    eqToIso ((concat_obj_le s t₁ h).trans (concat_obj_le s t₂ h).symm)
  else
    tailIsoUpper s t₁ t₂ e (i - s.length) i (by omega) (by omega) (by omega)

private theorem tailIso_le_hom {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (tailIso s t₁ t₂ e i hi).hom =
      eqToHom ((concat_obj_le s t₁ h).trans (concat_obj_le s t₂ h).symm) := by
  unfold tailIso
  simp only [dif_pos h, eqToIso.hom]

private theorem tailIso_gt {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    tailIso s t₁ t₂ e i hi = tailIsoUpper s t₁ t₂ e j i hij hj hjl := by
  have hne : ¬ i ≤ s.length := by omega
  unfold tailIso
  rw [dif_neg hne]
  exact tailIsoUpper_congr s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl

theorem concat_equiv_of_tail_iso {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (hzero : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (hmap : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (hcenter : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.concat t₁).toSeq.Equiv (s.concat t₂).toSeq := by
  have hlenc : (s.concat t₁).length = (s.concat t₂).length := by
    rw [concat_length, concat_length, hlen]
  refine toSeq_equiv_of_iso (s.concat t₁) (s.concat t₂) hlenc
    (fun i hi => tailIso s t₁ t₂ e i (hi.trans_eq (concat_length s t₁))) ?_ ?_ ?_
  · simp only [tailIso_le_hom s t₁ t₂ e 0 (Nat.zero_le s.length), concat_isoZero_hom,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (concat_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [tailIso_le_hom s t₁ t₂ e (i + 1) h1, tailIso_le_hom s t₁ t₂ e i hlt.le,
        concat_map_lt s t₂ hlt, concat_map_lt s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have h0lt : 0 < t₁.length := by omega
      have h1le : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 h1le).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        hmap 0 h0lt
      simp only [tailIso_gt s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos h1le, tailIsoUpper_hom,
        tailIso_le_hom s t₁ t₂ e s.length le_rfl, concat_map_junction,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% hzero]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have hj3 : i - s.length < t₁.length := by omega
      simp only [tailIso_gt s t₁ t₂ e (i + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        tailIso_gt s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, tailIsoUpper_hom,
        concat_map_gt s t₂ hgt, concat_map_gt s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (hmap (i - s.length) hj3)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (concat_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [tailIso_le_hom s t₁ t₂ e i hlt.le, concat_center_lt s t₂ hlt,
        concat_center_lt s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have h0lt : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← hzero, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [tailIso_le_hom s t₁ t₂ e s.length le_rfl, concat_center_junction,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← hcenter 0 h0lt]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have hj3 : i - s.length < t₁.length := by omega
      simp only [tailIso_gt s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, tailIsoUpper_hom,
        concat_center_gt s t₂ hgt, concat_center_gt s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← hcenter (i - s.length) hj3]
      simp only [← Scheme.IdealSheafData.comap_comp]

theorem concat_equiv_of_tail_equiv {X : Scheme.{u}} (s : BlowupData X)
    (t₁ t₂ : BlowupData (s.obj s.length)) (h : t₁.toSeq.Equiv t₂.toSeq) :
    (s.concat t₁).toSeq.Equiv (s.concat t₂).toSeq := by
  obtain ⟨hlen, e, hzero, hmap, hcenter⟩ := h
  have hl1 : t₁.toSeq.length = t₁.length := toSeq_length t₁
  have hl2 : t₂.toSeq.length = t₂.length := toSeq_length t₂
  refine concat_equiv_of_tail_iso s t₁ t₂ (by omega) (fun i hi => e i (by omega)) ?_ ?_ ?_
  · rw [← toSeq_isoZero t₂, ← toSeq_isoZero t₁]
    exact hzero
  · intro i hi
    rw [← toSeq_blowupMap t₂ i, ← toSeq_blowupMap t₁ i]
    exact hmap i (by omega)
  · intro i hi
    rw [← toSeq_center t₂ i, ← toSeq_center t₁ i]
    exact hcenter i (by omega)

end BlowupData

namespace MarkedBlowupData

theorem concat_equiv_of_tail_equiv {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupData p I m E)
    (T₁ T₂ : MarkedBlowupData (S.proj S.length ≫ p) (S.ideal S.length) m (S.boundary S.length))
    (hinv : IsoInvariance.{u})
    (h : T₁.toMarkedSeq.toBlowupSeq.Equiv T₂.toMarkedSeq.toBlowupSeq) :
    ((S.concat T₁ hinv).toMarkedSeq.toBlowupSeq).Equiv
      ((S.concat T₂ hinv).toMarkedSeq.toBlowupSeq) := by
  rw [toMarkedSeq_toBlowupSeq, toMarkedSeq_toBlowupSeq] at h
  have key := BlowupData.concat_equiv_of_tail_equiv S.toBlowupData T₁.toBlowupData
    T₂.toBlowupData h
  rw [toMarkedSeq_toBlowupSeq, toMarkedSeq_toBlowupSeq, concat_toBlowupData,
    concat_toBlowupData]
  exact key

end MarkedBlowupData

end Hironaka
