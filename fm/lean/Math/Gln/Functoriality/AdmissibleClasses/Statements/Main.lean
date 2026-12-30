import Gln.Functoriality.AdmissibleClasses.Statements.SolubleBelowTower
open NumberField
namespace AutomorphicRepresentation
def HasCyclicOrA5Sections (Γ : Type) [Group Γ] : Prop := ∀ (H : Subgroup Γ) (N : Subgroup H) [N.Normal], IsSimpleGroup (H ⧸ N) →
  IsCyclic (H ⧸ N) ∨ Nonempty (H ⧸ N ≃* alternatingGroup (Fin 5))
def Guards : Prop :=
  (∀ (K : Type) [Field K] [NumberField K], (SolubleTowers.Admissible K → IsSolubleBelowCyclicA5Tower K) ∧ (Module.finrank ℚ K ≤ 5 → IsSolubleBelowCyclicA5Tower K) ∧
    ∀ F : Subfield K, IsTotallyReal F → Module.finrank F K ≤ 5 → IsSolubleBelowCyclicA5Tower K) ∧
  (∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M], IsGalois F M →
    (IsCyclicA5Tower F M ↔ HasCyclicOrA5Sections Gal(M/F)) ∧ (IsTotallyReal F → IsCyclicA5Tower F M → IsSolubleBelowCyclicA5Tower M ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K M] [IsScalarTower F K M],
        IsCyclicA5Admissible K ∧ (Group.IsSolvable Gal(M/K) → IsSolubleBelowCyclicA5Tower K))) ∧
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsSolubleBelowCyclicA5Tower K ∧ ¬ SolubleTowers.Admissible K
def A5FunctorialitySolubleBelowTower : Prop := FunctorialityWithA5Transfers ∧ TransfersAlongA5Subfields ∧ TransfersAlongCyclicA5Towers ∧ StrongArtinCyclicA5 ∧ FunctorialitySolubleBelowTower ∧ LocalCorrespondence.LLC ∧ Guards
def Final : Prop := A5FunctorialitySolubleBelowTower ∧ FunctorialityOverCyclicA5Fields
end AutomorphicRepresentation
