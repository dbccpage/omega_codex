import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Charts.ControlledTransform
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Charts.HypersurfaceRestrict
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.ClopenPiece
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNCUnit
import Gln.AlgebraicGeometry.Resolution.Derivations.CenterOrderCompare
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.SchemeLemmas
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqBookkeeping
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem noetherianSpace_boundary_subscheme (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.isNoetherian
  have hemb := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι
  exact hemb.toIsEmbedding.toIsInducing.noetherianSpace

abbrev relevantLocus (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
    connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult}

theorem isClosed_relevantLocus (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsClosed (relevantLocus T j hj) := by
  have := noetherianSpace_boundary_subscheme T hV j hj
  exact TopologicalSpace.NoetherianSpace.isClosed_setOf_connectedComponent_subset
    ↥(T.boundary.get ⟨j, hj⟩).subscheme
    (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult)

theorem preIdeal_eq_pieceIdeal (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (relevantLocus T j hj)) :
    DivisorRedStep.preIdeal T j hj =
      pieceIdeal (T.boundary.get ⟨j, hj⟩) ⟨relevantLocus T j hj, h⟩ :=
  DivisorRedStep.preIdeal_eq_ker T j hj h

theorem preIdeal_eq_top_of_not_isOpen_relevantLocus (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (relevantLocus T j hj)) :
    DivisorRedStep.preIdeal T j hj = ⊤ :=
  DivisorRedStep.preIdeal_eq_top T j hj h

theorem isSmoothDivisor_boundary_get (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsSmoothDivisor T.structMap (T.boundary.get ⟨j, hj⟩) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  exact ((coordinates_lemma28 T.structMap T.boundary).1 hV.snc).1 _ hmem

theorem support_preIdeal_subset_coSupport (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    (((DivisorRedStep.preIdeal T j hj).support : Set ↥T.scheme)) ⊆ coSupport T.ideal T.mult := by
  by_cases h : IsOpen (relevantLocus T j hj)
  · have hcl : IsClosed (((⟨relevantLocus T j hj, h⟩ :
        (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :
          Set ↥(T.boundary.get ⟨j, hj⟩).subscheme)) := isClosed_relevantLocus T hV j hj
    rw [preIdeal_eq_pieceIdeal T j hj h,
      support_pieceIdeal (T.boundary.get ⟨j, hj⟩) ⟨relevantLocus T j hj, h⟩ hcl]
    rintro y ⟨x, hx, rfl⟩
    have hx' : connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' coSupport T.ideal T.mult := hx
    exact hx' mem_connectedComponent
  · rw [preIdeal_eq_top_of_not_isOpen_relevantLocus T j hj h]
    intro x hx
    have hx' : x ∈ (⊤ : T.scheme.IdealSheafData).support := hx
    rw [mem_support_iff_stalkIdeal_ne_top] at hx'
    exact absurd (stalkIdeal_top x) hx'

theorem smooth_subschemeι_preIdeal_comp (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    Smooth ((DivisorRedStep.preIdeal T j hj).subschemeι ≫ T.structMap) := by
  have hsmp : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  by_cases h : IsOpen (relevantLocus T j hj)
  · have hsm : AlgebraicGeometry.Smooth
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structMap) :=
      ((isSmoothDivisor_iff T.structMap (T.boundary.get ⟨j, hj⟩)).1
        (isSmoothDivisor_boundary_get T hV j hj)).2
    rw [preIdeal_eq_pieceIdeal T j hj h]
    exact smooth_subschemeι_pieceIdeal_comp (T.boundary.get ⟨j, hj⟩)
      ⟨relevantLocus T j hj, h⟩ (isClosed_relevantLocus T hV j hj) T.structMap
  · rw [preIdeal_eq_top_of_not_isOpen_relevantLocus T j hj h]
    exact ((isSmoothDivisor_iff T.structMap (⊤ : T.scheme.IdealSheafData)).1
      (isSmoothDivisor_top T.structMap)).2

theorem exists_etaleChart_preIdeal (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) (x : ↥T.scheme)
    (hx : x ∈ (DivisorRedStep.preIdeal T j hj).support) :
    ∃ (U : T.scheme.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleChart T.structMap U n)
      (a : ℕ → Option (Fin n)) (b : Fin n),
      a j = some b ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length), a i = none →
        restrictIdeal (T.boundary.get ⟨i, hi⟩) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < T.boundary.length) (t : Fin n), a i = some t →
        restrictIdeal (T.boundary.get ⟨i, hi⟩) U = c.coordIdeal {t}) ∧
      (∀ (i i' : ℕ), i < T.boundary.length → i' < T.boundary.length →
        ∀ t : Fin n, a i = some t → a i' = some t → i = i') ∧
      restrictIdeal (DivisorRedStep.preIdeal T j hj) U = c.coordIdeal {b} := by
  classical
  by_cases hopen : IsOpen (relevantLocus T j hj)
  · have hWclosed : IsClosed (relevantLocus T j hj) := isClosed_relevantLocus T hV j hj
    have hpre : DivisorRedStep.preIdeal T j hj =
        pieceIdeal (T.boundary.get ⟨j, hj⟩)
          (⟨relevantLocus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) :=
      preIdeal_eq_pieceIdeal T j hj hopen
    have h1 : x ∈ ((pieceIdeal (T.boundary.get ⟨j, hj⟩)
        (⟨relevantLocus T j hj, hopen⟩ :
          (T.boundary.get ⟨j, hj⟩).subscheme.Opens)).support : Set ↥T.scheme) := by
      rw [← hpre]
      exact hx
    rw [support_pieceIdeal (T.boundary.get ⟨j, hj⟩)
      (⟨relevantLocus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) hWclosed] at h1
    obtain ⟨U₀, hxU₀, hU₀⟩ := exists_opens_preimage_le (T.boundary.get ⟨j, hj⟩)
      (⟨relevantLocus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) x h1
    obtain ⟨U₁, hxU₁, n, c, a, hinj, hnone, hsome⟩ :=
      (((coordinates_lemma28 T.structMap T.boundary).1 hV.snc).2 x).exists_chart
    have hUle : U₀ ⊓ U₁ ≤ U₁ := inf_le_right
    have hxU : x ∈ U₀ ⊓ U₁ := ⟨hxU₀, hxU₁⟩
    have hpreU : ((T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹ᵁ (U₀ ⊓ U₁)) ≤
        (⟨relevantLocus T j hj, hopen⟩ : (T.boundary.get ⟨j, hj⟩).subscheme.Opens) := by
      intro y hy
      exact hU₀ hy.1
    have hrestr : restrictIdeal (DivisorRedStep.preIdeal T j hj) (U₀ ⊓ U₁) =
        restrictIdeal (T.boundary.get ⟨j, hj⟩) (U₀ ⊓ U₁) := by
      rw [hpre]
      exact restrictIdeal_pieceIdeal_of_preimage_le _ _ hWclosed _ hpreU
    have hajne : a j ≠ none := by
      intro haj
      have h2 : restrictIdeal (T.boundary.get ⟨j, hj⟩) U₁ = ⊤ := by
        simpa only [List.get_eq_getElem] using hnone j hj haj
      have h3 : restrictIdeal (DivisorRedStep.preIdeal T j hj) (U₀ ⊓ U₁) = ⊤ := by
        rw [hrestr]
        exact restrictIdeal_eq_top_of_le _ hUle h2
      exact notMem_support_of_restrictIdeal_eq_top _ _ x hxU h3 hx
    have hsplit : ∀ o : Option (Fin n), o ≠ none → ∃ b : Fin n, o = some b := by
      intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hsplit (a j) hajne
    refine ⟨U₀ ⊓ U₁, hxU, n, c.restrict hUle, a, b, hb, ?_, ?_, ?_, ?_⟩
    · intro i hi hai
      refine restrictIdeal_eq_top_of_le _ hUle ?_
      simpa only [List.get_eq_getElem] using hnone i hi hai
    · intro i hi t hai
      refine restrictIdeal_coordIdeal_of_le hUle c _ {t} ?_
      simpa only [List.get_eq_getElem] using hsome i hi t hai
    · intro i i' hi hi' t h4 h5
      exact hinj i hi i' hi' t h4 h5
    · rw [hrestr]
      refine restrictIdeal_coordIdeal_of_le hUle c _ {b} ?_
      simpa only [List.get_eq_getElem] using hsome j hj b hb
  · exfalso
    rw [preIdeal_eq_top_of_not_isOpen_relevantLocus T j hj hopen] at hx
    exact (mem_support_iff_stalkIdeal_ne_top (⊤ : T.scheme.IdealSheafData) x).1 hx
      (stalkIdeal_top x)

theorem isEffectiveCartier_preIdeal (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsEffectiveCartier (DivisorRedStep.preIdeal T j hj) := by
  have hsmp : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  by_cases h : IsOpen (relevantLocus T j hj)
  · rw [preIdeal_eq_pieceIdeal T j hj h]
    exact isEffectiveCartier_pieceIdeal (T.boundary.get ⟨j, hj⟩)
      ⟨relevantLocus T j hj, h⟩ (isClosed_relevantLocus T hV j hj)
      (((isSmoothDivisor_iff T.structMap (T.boundary.get ⟨j, hj⟩)).1
        (isSmoothDivisor_boundary_get T hV j hj)).1)
  · rw [preIdeal_eq_top_of_not_isOpen_relevantLocus T j hj h]
    exact ((isSmoothDivisor_iff T.structMap (⊤ : T.scheme.IdealSheafData)).1
      (isSmoothDivisor_top T.structMap)).1

theorem divisorReduction_lemma14 (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    CoordinatesDef1 T.structMap (DivisorRedStep.preIdeal T j hj) T.boundary := by
  refine coordinates_lemma14 ?_
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZ⟩ :=
    exists_etaleChart_preIdeal T hV j hj x hx
  refine ⟨U, hxU, n, c, a, {b}, ?_, ?_, ?_, hZ⟩
  · intro i hi i' hi' t hti hti'
    exact hinj i i' hi hi' t hti hti'
  · intro i hi hni
    exact hnone i hi hni
  · intro i hi t hti
    exact hsome i hi t hti

theorem isBlowup_id_preIdeal (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj) :=
  isBlowup_id_of_isEffectiveCartier _ (isEffectiveCartier_preIdeal T hV j hj)

theorem exists_mul_pow_preIdeal_eq_ideal (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∃ J : T.scheme.IdealSheafData,
      DivisorRedStep.preIdeal T j hj ^ T.mult * J = T.ideal := by
  have := hV.isNoetherian
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  have hle : T.ideal ≤ DivisorRedStep.preIdeal T j hj ^ T.mult :=
    derivations_lemma2 T.structMap (DivisorRedStep.preIdeal T j hj) T.ideal T.boundary
      (divisorReduction_lemma14 T hV j hj) T.mult (support_preIdeal_subset_coSupport T hV j hj)
  exact IsEffectiveCartier.exists_mul_eq
    ((isEffectiveCartier_preIdeal T hV j hj).pow T.mult) hle

theorem preIdeal_center_order :
    ∀ (T : MarkedTriple.{u}) (_ : T.Valid) (j : ℕ) (hj : j < T.boundary.length),
      (((DivisorRedStep.preIdeal T j hj).support : Set ↥T.scheme)) ⊆
        coSupport T.ideal T.mult :=
  fun T hV j hj => support_preIdeal_subset_coSupport T hV j hj

theorem preIdeal_center_blowup :
    ∀ (T : MarkedTriple.{u}) (_ : T.Valid) (j : ℕ) (hj : j < T.boundary.length),
      IsBlowup (𝟙 T.scheme) (DivisorRedStep.preIdeal T j hj) :=
  fun T hV j hj => isBlowup_id_preIdeal T hV j hj

theorem preIdeal_center_smooth :
    ∀ (T : MarkedTriple.{u}) (_ : T.Valid) (j : ℕ) (hj : j < T.boundary.length),
      Smooth ((DivisorRedStep.preIdeal T j hj).subschemeι ≫ T.structMap) :=
  fun T hV j hj => smooth_subschemeι_preIdeal_comp T hV j hj

theorem divisorReduction_lemma23 :
    ∀ (T : MarkedTriple.{u}) (_ : T.Valid) (j : ℕ) (hj : j < T.boundary.length),
      CoordinatesDef1 T.structMap (DivisorRedStep.preIdeal T j hj) T.boundary :=
  fun T hV j hj => divisorReduction_lemma14 T hV j hj

theorem preIdeal_center_twist :
    ∀ (T : MarkedTriple.{u}) (_ : T.Valid)
      (_ : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (j : ℕ)
      (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        DivisorRedStep.preIdeal T j hj ^ T.mult * J = T.ideal :=
  fun T hV _ j hj => exists_mul_pow_preIdeal_eq_ideal T hV j hj

end Hironaka

end
