import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.CongruenceSubgroupIndex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LevelCosetRepresentatives

theorem exists_finset_congruence_coset_reps {E : Type} [Field E] [NumberField E] (w : AdelicSymplecticBasics.Pl E) (N m : ℕ) :
    ∃ Q : Finset (AutomorphicComparison.GLv (Fin N) w), (∀ q ∈ Q, q ∈ UnitaryTraceFormula.Kw w N) ∧ ∀ x ∈ UnitaryTraceFormula.Kw w N, ∃ q ∈ Q, q⁻¹ * x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m :=
  ArtinGaloisProofs.UnitaryCountDimensionReduction.fin_cosets (ArtinGaloisProofs.UnitaryCountDimensionReduction.isCompact_integralSubgroup w N) (ArtinGaloisProofs.UnitaryCountDimensionReduction.isOpen_congruenceSubgroup₇ w N m)

end ArtinAllFieldsProofs.LevelCosetRepresentatives
