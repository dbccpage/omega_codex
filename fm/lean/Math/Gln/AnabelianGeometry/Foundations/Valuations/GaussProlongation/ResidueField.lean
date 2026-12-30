import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.ResidueDegreeBound
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem gaussProlongation_residueField : M0_Res := by
  intro l _ Ω κ F _ _ _ _ b t U hF ht hU
  letI : Algebra κ (IsLocalRing.ResidueField U) := (ConstantResidueEmbedding b U hU).toAlgebra
  have halg : ∀ (c : b.O) h, algebraMap κ (IsLocalRing.ResidueField U) (b.r c) =
      IsLocalRing.residue U ⟨algebraMap Ω F c, h⟩ := fun c h => constantResidueEmbedding_apply b U hU c h
  obtain ⟨x0, hx0, halg0⟩ := hF.2.1
  haveI : FiniteDimensional Ω⟮t⟯ F := finiteDimensional_adjoin_of_transcendental₂ hF.1 x0 hx0 halg0 t ht
  refine ⟨IsLocalRing.ResidueField U, inferInstance, inferInstance, IsLocalRing.residue U, ?_, inferInstance,
    IsLocalRing.residue_surjective, fun c h => (halg c h).symm⟩
  set tb := IsLocalRing.residue U ⟨t, parameter_mem_prolongation b U hU⟩ with htb
  have hrk : Module.rank (IntermediateField.adjoin κ {tb}) (IsLocalRing.ResidueField U) ≤ Module.finrank Ω⟮t⟯ F := by
    apply rank_le
    intro s hs
    have := card_le_finrank_of_residue_linearIndependent b U hU halg (fun i : s => (i : IsLocalRing.ResidueField U)) hs
    simpa using this
  haveI : FiniteDimensional (IntermediateField.adjoin κ {tb}) (IsLocalRing.ResidueField U) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrk Cardinal.natCast_lt_aleph0)
  refine ⟨?_, ⟨tb, transcendental_residue_parameter b U hU halg, Algebra.IsAlgebraic.of_finite _ _⟩, residue_mem_range_of_isAlgebraic b U halg⟩
  obtain ⟨s, hs⟩ := (⊤ : IntermediateField (IntermediateField.adjoin κ {tb}) (IsLocalRing.ResidueField U)).fg_of_noetherian
  refine ⟨insert tb s, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, ← adjoin_adjoin_left, hs, restrictScalars_top]
end PadicSections.G.LocalCurveModels
