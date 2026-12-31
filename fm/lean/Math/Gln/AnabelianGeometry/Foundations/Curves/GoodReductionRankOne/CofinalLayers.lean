import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.WithoutAutomorphism

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2Cof_holds : PositiveGenusLayersCofinal := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN
  have : FiniteDimensional L N := hN.1
  have : IsGalois L N := hN.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L N
  obtain ⟨hF, -, -, hS, hAc, halg⟩ := hC
  obtain ⟨E, ⟨hEM, hEf, hEg⟩, ⟨gE, hgE, hgenE⟩, haE⟩ :=
    genRigCofFree k₁ L A inferInstance hAc halg hF p l hp inferInstance hl hpl.symm hP (Set.range S) hS
      (α : twT k₁ L A l (Set.range S))
  have : FiniteDimensional L E := hEf
  have : IsGalois L E := hEg
  refine ⟨IntermediateField.restrict hEM, ⟨?_, ?_⟩, ?_, gE, by omega, ?_⟩
  · exact (IntermediateField.restrictAlgEquiv hEM).toLinearEquiv.finiteDimensional
  · exact IsGalois.of_algEquiv (IntermediateField.restrictAlgEquiv hEM)
  · have e : N = IntermediateField.adjoin L {(α : twT k₁ L A l (Set.range S))} := by
      rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
    rw [e, IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_restrict]
    exact haE
  · unfold grdOneGen grdOneIota
    letI : Algebra k₁ E := ((algebraMap L E).comp (algebraMap k₁ L)).toAlgebra
    letI : Algebra k₁ (IntermediateField.restrict hEM) :=
      ((algebraMap L (IntermediateField.restrict hEM)).comp (algebraMap k₁ L)).toAlgebra
    exact grdOne2Conj_genus (RingEquiv.refl k₁) (IntermediateField.restrictAlgEquiv hEM).toRingEquiv
      (fun c => (IntermediateField.restrictAlgEquiv hEM).commutes (algebraMap k₁ L c)) hgenE

end G
end PadicSections
