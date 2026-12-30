import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.UnitaryGroupDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.DegreeOnePlaces

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces)
open UnitaryBaseChange (IsIrreducibleSubrepresentation)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
namespace UnitaryFieldDictionary
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ}

theorem two_mul_card_complexPlaces₂ : 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) = Module.finrank ℚ K := by
  have h4 : InfinitePlace.nrComplexPlaces K = Fintype.card (AutomorphicRepresentationsGL.CP K) := by convert rfl
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h0 : InfinitePlace.nrRealPlaces K = 0 := nrRealPlaces_eq_zero_iff.2 inferInstance
  omega

theorem big (h : AutomorphyLifting.IsDefiniteUnitaryBaseField l (n + 1) K) : UnitaryTraceFormula.Big K (n + 1 + 1) := by
  obtain ⟨un, ov, ex, -, sp, -⟩ := UnitaryDatumConstruction₂.dict K h.fd
  refine ⟨un, fun w hw => ?_⟩
  obtain ⟨P, hP⟩ := ex w
  have ns : ¬ PolarisedDeformation.Spl K P := fun e => (((sp w P hP).1 e) hw)
  have := (h.q P hP.1).resolve_left ns
  rw [S1.residueCard_eq_absNorm₁₀ hP] at this
  have e : SymplecticTransfer.qv w = Ideal.absNorm w.asIdeal := rfl
  rw [e]
  exact_mod_cast this
end UnitaryFieldDictionary
open UnitaryFieldDictionary
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ}

theorem baseField_conditions_and_split_over_ell [Fact l.Prime] (h : AutomorphyLifting.IsDefiniteUnitaryBaseField l (n + 1) K) : UnitaryTraceFormula.IsLargeCMField K (n + 1) ∧ UnitaryTraceFormula.IsLargeCMField K (n + 1 + 1) ∧ ∀ w ∈ UnitaryTraceFormula.ovP K l, cP w ≠ w := by
  have c := two_mul_card_complexPlaces₂ (K := K)
  have d := h.d
  have b : UnitaryTraceFormula.IsLargeCMField K (n + 1 + 1) := ⟨big h, by omega, by omega⟩
  refine ⟨UnitaryTraceFormula.AttachedGaloisRepresentation.baseFieldCondition_pred b, b, fun w hw => ?_⟩
  obtain ⟨un, ov, ex, -, sp, pm, -⟩ := UnitaryDatumConstruction₂.dict K h.fd
  obtain ⟨P, hP⟩ := ex w
  exact (sp w P hP).1 (h.ell P hP.1 ((pm l w P hP).2 hw)).1

end AutomorphyLifting.U
