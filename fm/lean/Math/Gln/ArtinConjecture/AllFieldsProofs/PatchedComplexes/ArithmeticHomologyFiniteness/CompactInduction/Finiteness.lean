import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.EquivariantFunctions
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.Finiteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.Finiteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.NeatSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.NormalSubgroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_homology_chains_compactInduction {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) {R : Type} [CommRing R] [IsNoetherianRing R] {S} (lev : IsLev p S)
    {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) {W : Rep.{0} R J} [Module.Finite R W] (i) :
    Module.Finite R (((chains X S (idRel N R S) A).obj ((compactInductionFunctor R S J).obj W)).homology i) := by
  obtain ⟨e⟩ := chains_compactInduction_iso_functionChainComplex X hA h W
  have e1 := HomologicalComplex.homologyMapIso e i
  suffices hM : Module.Finite R ((functionChainComplex X S (typedJ S J W) A).homology i) from Module.Finite.equiv e1.symm.toLinearEquiv
  obtain ⟨J', le, h', neat, nor, fi⟩ := exists_neat_normal_finiteIndex X lev h
  refine finite_of_normal X hA h h' le nor fi (fun W' _ j => ?_) W i
  rcases hA with rfl | rfl
  · exact finite_homology_neat_empty_support X lev h' neat W' j
  · exact finite_homology_neat_full_support X lev h' neat W' j

end ArtinAllFieldsProofs.NeatLevelResolution
