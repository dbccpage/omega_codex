import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open ArtinSoluble ArtinSoluble.Z

namespace ArtinAllFieldsLemmas.FixedFieldFiniteDimensional

theorem finite_fixedField (H : OpenSubgroup GQ) :
    FiniteDimensional ℚ (IntermediateField.fixedField H.toSubgroup : IntermediateField ℚ Qb) := by
  have h : (IntermediateField.fixedField H.toSubgroup : IntermediateField ℚ Qb).fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  rw [← InfiniteGalois.isOpen_iff_finite, h]
  exact H.isOpen

end ArtinAllFieldsLemmas.FixedFieldFiniteDimensional

theorem ArtinAllFieldsProofs.Z.G.nFEAll_holds : ArtinAllFieldsProofs.Z.G.BaseIsNumberFieldAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.BaseIsNumberFieldAllPrimes ArtinAllFieldsProofs.Z.G.BaseIsNumberField
  intro p _ B
  have := ArtinAllFieldsLemmas.FixedFieldFiniteDimensional.finite_fixedField B.E
  exact { to_charZero := inferInstance, to_finiteDimensional := this }
