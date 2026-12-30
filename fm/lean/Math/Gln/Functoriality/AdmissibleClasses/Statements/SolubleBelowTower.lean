import Gln.Functoriality.AdmissibleClasses.Statements.FieldClass
open NumberField
namespace AutomorphicRepresentation
def IsSolubleBelowCyclicA5Tower (K : Type) [Field K] : Prop := ∃ (F : Subfield K) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
  IsTotallyReal F ∧ IsGalois F M ∧ IsCyclicA5Tower F M ∧ Group.IsSolvable Gal(M/K)
def FunctorialitySolubleBelowTower : Prop := Par.FunctorialityAndRigidityOverClass fun K _ => IsSolubleBelowCyclicA5Tower K
theorem IsSolubleBelowCyclicA5Tower.five {K : Type} [Field K] (h : IsSolubleBelowCyclicA5Tower K) : IsCyclicA5Admissible K :=
  let ⟨F, M, a, b, c, d, e, f, _⟩ := h
  ⟨F, M, a, b, c, d, e, f⟩
end AutomorphicRepresentation
