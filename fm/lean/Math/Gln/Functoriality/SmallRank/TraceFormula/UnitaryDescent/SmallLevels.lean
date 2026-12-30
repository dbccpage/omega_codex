import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.UnitaryCosetCount
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryUniqueness.IwahoriFactorisation
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
theorem smallLevelFixedVectors_holds : SmallLevelFixedVectors := fun E _ _ _ n v hE hv hn => by
  refine ⟨fun j hj => .inr ⟨fun _ => 1, Matrix.diagonal_one.symm, .inr ⟨⟨j, hj, rfl⟩, fun a b _ => le_rfl, fun a b _ => rfl, rfl,
    fun a b _ => rfl⟩⟩, fun σ hs y => ?_⟩
  have ho : {g : LocalOddUnitary n v | σ.π g y = y} ∈ 𝓝 (1 : LocalOddUnitary n v) := (hs y).mem_nhds (by simp)
  obtain ⟨X, hX, hsub⟩ := (mem_nhds_subtype _ _ _).1 ho
  obtain ⟨m, hm⟩ := UnitaryLift.UnitaryFunctionalUniqueness.exists_semilocalCongruenceSubgroup_subset₂ (ι := OddUnitaryIndex n) (v := v) (N := X) (by simpa using hX)
  refine ⟨m + 1, by omega, mem_fx_iff₂.2 fun g hg => hsub (hm _ (UnitaryLift.UnitaryFunctionalUniqueness.mem_semilocalCongruenceSubgroup₂.2 fun w => ?_))⟩
  rw [Subgroup.mem_comap] at hg
  have hg' : g ∈ UnitaryLevelPullback (PrincipalLevelSubgroup n v (m + 1)) := hg
  rw [JacquetHeckeEigenvector.Jeq hv (Nat.succ_pos m)] at hg'
  exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ m) (UnitaryLift.UnitaryMatrixIdentities.mem_J.1 hg' w)
end UnitaryBaseChange.UnitaryDescentAscent
