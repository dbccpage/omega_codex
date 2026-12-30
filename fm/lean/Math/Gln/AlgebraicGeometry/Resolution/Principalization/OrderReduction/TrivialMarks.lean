import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransform
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.ConcatTailEquiv
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem strictTransform_unitIdeal {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    strictTransform f Z ⊤ = ⊤ := by
  have h := totalTransform_le_strictTransform f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ strictTransform f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem BlowupData.transport_top {X : Scheme.{u}} (d : BlowupData X) (i : ℕ) :
    d.transport i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [BlowupData.transport_zero]
      simp
  | succ i ih =>
      rw [BlowupData.transport_succ, ih, strictTransform_unitIdeal]

structure BlowupData.EquivData {X : Scheme.{u}} (s₁ s₂ : BlowupData X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  orderReductionField6 : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  orderReductionField5 : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  orderReductionField1 : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def BlowupData.EquivData.topIso {X : Scheme.{u}} {s₁ s₂ : BlowupData X} (e : s₁.EquivData s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem comap_refl_center {X : Scheme.{u}} (s : BlowupData X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def BlowupData.equivDataRefl {X : Scheme.{u}} (s : BlowupData X) : s.EquivData s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  orderReductionField6 := by rw [Iso.refl_hom, Category.id_comp]
  orderReductionField5 := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  orderReductionField1 := fun i _ => comap_refl_center s i

structure BlowupData.RelEquivData {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : BlowupData Y₁) (t₂ : BlowupData Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  orderReductionField6 : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  orderReductionField5 : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  orderReductionField1 : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def BlowupData.EquivData.toRelEquivData {X : Scheme.{u}} {s₁ s₂ : BlowupData X}
    (e : s₁.EquivData s₂) : BlowupData.RelEquivData (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  orderReductionField6 := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.orderReductionField6
  orderReductionField5 := e.orderReductionField5
  orderReductionField1 := e.orderReductionField1

private theorem nontrivialPart_nil {X : Scheme.{u}} :
    MarkedTriple.nontrivialPart ([] : List X.IdealSheafData) = [] := rfl

private theorem nontrivialPart_cons_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    MarkedTriple.nontrivialPart ((⊤ : X.IdealSheafData) :: L)
      = MarkedTriple.nontrivialPart L := by
  simp [MarkedTriple.nontrivialPart]

private theorem nontrivialPart_cons_ne {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    MarkedTriple.nontrivialPart (D :: L) = D :: MarkedTriple.nontrivialPart L := by
  simp [MarkedTriple.nontrivialPart, h]

private theorem nontrivialPart_singleton {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    MarkedTriple.nontrivialPart [D] = [D] := by
  rw [nontrivialPart_cons_ne h, nontrivialPart_nil]

theorem MarkedTriple.boundaryEquiv_of_take_succ {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : MarkedTriple.BoundaryEquiv (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    MarkedTriple.BoundaryEquiv (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [MarkedTriple.boundaryEquiv_iff] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, MarkedTriple.nontrivialPart_append, MarkedTriple.nontrivialPart_append,
    nontrivialPart_singleton h₁, nontrivialPart_singleton h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [MarkedTriple.boundaryEquiv_iff]
    exact hA
  · simpa using hB

theorem MarkedTriple.not_boundaryEquiv_nil_take_succ {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ MarkedTriple.BoundaryEquiv ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro hEq
  rw [MarkedTriple.boundaryEquiv_iff] at hEq
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, MarkedTriple.nontrivialPart_append, nontrivialPart_singleton h,
    nontrivialPart_nil] at hEq
  have hlen := congrArg List.length hEq
  simp [List.length_append] at hlen

end Hironaka

end
