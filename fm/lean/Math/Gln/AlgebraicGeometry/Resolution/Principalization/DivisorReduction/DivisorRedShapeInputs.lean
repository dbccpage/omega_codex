import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedShape
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStepRules
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.SeqLevels
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace DivisorRedStep

private theorem boundary_le_ker {X : Scheme.{u}} (D : X.IdealSheafData) {W : Scheme.{u}}
    (g : W ⟶ D.subscheme) : D ≤ AlgebraicGeometry.Scheme.Hom.ker (g ≫ D.subschemeι) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι D).ge.trans
    (AlgebraicGeometry.Scheme.Hom.le_ker_comp g _)

abbrev boundaryCompLocus (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' Hironaka.coSupport T.ideal T.mult}

abbrev boundaryCompOpens (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen (boundaryCompLocus T j hj)) :
    (T.boundary.get ⟨j, hj⟩).subscheme.Opens :=
  ⟨boundaryCompLocus T j hj, h⟩

theorem one_le_mult_of_valid (T : MarkedTriple.{u}) (hV : T.Valid) : 1 ≤ T.mult :=
  hV.one_le_mult

theorem isSmoothDivisor_boundary_comap_isoZero (T : MarkedTriple.{u}) (hV : T.Valid) (j : ℕ)
    (hj : j < T.boundary.length) (s : T.Seq) :
    IsSmoothDivisor (s.stageMap 0) ((T.boundary.get ⟨j, hj⟩).comap s.isoZero.hom) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
    simp only [List.get_eq_getElem]
    exact List.getElem_mem hj
  have hD : IsSmoothDivisor T.structMap (T.boundary.get ⟨j, hj⟩) :=
    ((coordinates_lemma28 T.structMap T.boundary).1 hV.snc).1 _ hmem
  rw [MarkedBlowupSeq.stageMap_zero]
  exact ChartTransport.isSmoothDivisor_comap_iso T.structMap s.toBlowupSeq.isoZero _ hD

theorem preIdeal_eq_ker_of_isOpen_boundaryCompLocus (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : IsOpen (boundaryCompLocus T j hj)) :
    preIdeal T j hj =
      AlgebraicGeometry.Scheme.Hom.ker
        ((boundaryCompOpens T j hj h).ι ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  preIdeal_eq_ker_of_isOpen T j hj h

theorem preIdeal_eq_top_of_not_isOpen_boundaryCompLocus (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (h : ¬ IsOpen (boundaryCompLocus T j hj)) :
    preIdeal T j hj = ⊤ :=
  preIdeal_eq_top_of_not_isOpen T j hj h

theorem support_preIdeal_subset_support_boundary (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((preIdeal T j hj).support : Set ↥T.scheme) ⊆
      ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme) := by
  by_cases h : IsOpen (boundaryCompLocus T j hj)
  · rw [preIdeal_eq_ker_of_isOpen_boundaryCompLocus T j hj h]
    exact SetLike.coe_subset_coe.mpr
      (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
        (boundary_le_ker (T.boundary.get ⟨j, hj⟩) (boundaryCompOpens T j hj h).ι))
  · rw [preIdeal_eq_top_of_not_isOpen_boundaryCompLocus T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _

def DivisorReductionDef1 (T : MarkedTriple.{u}) (j : ℕ) (hj : j < T.boundary.length) : Prop :=
  ∀ h : IsOpen (boundaryCompLocus T j hj),
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((AlgebraicGeometry.Scheme.Hom.ker
            ((boundaryCompOpens T j hj h).ι ≫
              (T.boundary.get ⟨j, hj⟩).subschemeι)).support : Set ↥T.scheme) =
      boundaryCompLocus T j hj

theorem isOpen_preimage_support_preIdeal (T : MarkedTriple.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (hc : DivisorReductionDef1 T j hj) :
    IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((preIdeal T j hj).support : Set ↥T.scheme)) := by
  by_cases h : IsOpen (boundaryCompLocus T j hj)
  · rw [preIdeal_eq_ker_of_isOpen_boundaryCompLocus T j hj h, hc h]
    exact h
  · rw [preIdeal_eq_top_of_not_isOpen_boundaryCompLocus T j hj h,
      AlgebraicGeometry.Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot,
      Set.preimage_empty]
    exact isOpen_empty

end DivisorRedStep

end Hironaka

end
