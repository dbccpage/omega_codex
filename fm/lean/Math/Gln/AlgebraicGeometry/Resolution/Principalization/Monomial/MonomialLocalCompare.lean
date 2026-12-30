import Mathlib
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.MonomialSplitCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

variable {X : Scheme.{u}}

private theorem foldr_ofFn_top {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem comap_mem_closure {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have hone : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [hone]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul_res]
      exact mul_mem iha ihb

private theorem image_comap_setOf (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, hEi⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [hEi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem isMonomialNear_def (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    IsMonomialNear E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem isMonomialNear_iff_mem_closure (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    IsMonomialNear E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [isMonomialNear_def]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [image_comap_setOf, ha, foldr_ofFn_top, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [image_comap_setOf, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [foldr_ofFn_top, ha]

theorem IsMonomialNear.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : IsMonomialNear E M x) :
    IsMonomialNear E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (isMonomialNear_iff_mem_closure E M x).mp hM
  refine (isMonomialNear_iff_mem_closure E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, hDw⟩ := hw
  have hDw' : D.comap U.ι = w := hDw
  subst hDw'
  by_cases hTopDegree : D = ⊤
  · have hone : D.comap U.ι = 1 := by
      simp [hTopDegree, Scheme.IdealSheafData.one_eq_top]
    rw [hone]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD hTopDegree, rfl⟩

theorem IsMonomialNear.congr_setOf {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : IsMonomialNear E M x) :
    IsMonomialNear E' M x :=
  hM.mono fun D hD hne => (((Set.ext_iff.mp h) D).mp ⟨hD, hne⟩).1

theorem IsMonomialNear.congr_boundaryEquiv {E E' : List X.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : IsMonomialNear E M x) :
    IsMonomialNear E' M x :=
  hM.congr_setOf h.setOf_mem_ne_top_eq

theorem isMonomialNear_congr {E E' : List X.IdealSheafData}
    (h : MarkedTriple.BoundaryEquiv E E') (M : X.IdealSheafData) (x : ↥X) :
    IsMonomialNear E M x ↔ IsMonomialNear E' M x :=
  ⟨fun hM => hM.congr_boundaryEquiv h, fun hM => hM.congr_boundaryEquiv h.symm⟩

theorem isLocallyMonomialTriple_withBoundary (hG : MonomialGeomInputs.{u})
    (T : MarkedTriple.{u}) (hT : IsLocallyMonomialTriple T)
    (E' : List T.scheme.IdealSheafData)
    (hE : MarkedTriple.BoundaryEquiv T.boundary E') :
    IsLocallyMonomialTriple (T.withBoundary E') :=
  { valid := hG.withBoundary_valid T hT.valid E' hE
    monomialNear := fun x hx => (hT.monomialNear x hx).congr_boundaryEquiv hE }

theorem IsMonomialNear.comap {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : IsMonomialNear E I (g y)) :
    IsMonomialNear (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (isMonomialNear_iff_mem_closure E I (g y)).mp h
  refine (isMonomialNear_iff_mem_closure (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine comap_mem_closure (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end MonomialStep

end Hironaka

end
