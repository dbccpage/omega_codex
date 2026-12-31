import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem p0_holds : P0 := by
  intro X
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have : IsAlgClosure X.F X.Ω := ⟨X.k, X.g⟩
  have : IsGalois X.F X.Ω := IsAlgClosure.isGalois X.F X.Ω
  have := ProSigmaFreeGroups.normal_map_unramifiedKernel X.F X.C Set.univ
  refine ⟨IsGalois.of_fixedField_normal_subgroup _, fun z a => (mem_fixedField_iff _ _).2 ?_⟩
  rintro _ ⟨s, -, rfl⟩
  exact s.2 ⟨z, mem_algebraicClosure_iff.1 a⟩
end ProPGrothendieck.Birational₂
