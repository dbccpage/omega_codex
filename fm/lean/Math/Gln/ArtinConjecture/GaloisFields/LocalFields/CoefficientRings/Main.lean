import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.CompletedUltrapower
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGaloisProofs.F8R_O

theorem coefficientRingProperties_holds : CoefficientRingProperties := by
  intro B c
  have := B.fp
  have := c.fin
  obtain ⟨π, h⟩ := exists_good c.Ep
  have hB := Obr_good h
  have hW := good_WW_of_good_Obr hB
  let ϖ : c.O := ⟨π, h.mem⟩
  have hdO : IsDiscreteValuationRing c.O := h.isDiscreteValuationRing_of_good
  have hdB : IsDiscreteValuationRing c.Br := hB.isDiscreteValuationRing_of_good
  have hdW : IsDiscreteValuationRing c.WW := hW.isDiscreteValuationRing_of_good
  have eO : IsLocalRing.maximalIdeal c.O = Ideal.span {ϖ} := h.maximalIdeal_eq
  refine ⟨⟨inferInstance, hdO, ?_, finite_residue h, h.isUnit_iff,
    ⟨inferInstance, hdB, ?_, ?_, hB.isUnit_iff⟩, inferInstance, hdW, ?_, ?_, ?_, hW.isUnit_iff⟩, ?_⟩
  · rw [eO]; exact h.adic
  · rw [show IsLocalRing.maximalIdeal c.Br = _ from hB.maximalIdeal_eq]; exact hB.adic
  · rw [eO, Ideal.map_span, Set.image_singleton,
      show IsLocalRing.maximalIdeal c.Br = _ from hB.maximalIdeal_eq]
    rfl
  · rw [show IsLocalRing.maximalIdeal c.WW = _ from hW.maximalIdeal_eq]; exact hW.adic
  · rw [eO, Ideal.map_span, Set.image_singleton,
      show IsLocalRing.maximalIdeal c.WW = _ from hW.maximalIdeal_eq]
    rfl
  · refine W_algClosed hB ?_ fun z hz => ball_teich hz
    rintro t (rfl | ht)
    · exact zero_mem _
    · exact Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ht))
  · intro c' hle z ⟨a, ha, hl⟩
    have hO : Oof B c.Ep ≤ Oof B c'.Ep := fun x hx => ⟨hle hx.1, hx.2⟩
    exact ⟨a, fun m => Subring.topologicalClosure_minimal _ ((Subring.closure_mono
      (Set.union_subset_union_left _ (Set.image_mono hO))).trans (Subring.le_topologicalClosure _))
      (Subring.isClosed_topologicalClosure _) (ha m), hl⟩

end ArtinGalois.Fam
