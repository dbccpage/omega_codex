import Gln.GaussianModel.Cohomology.Field.Defs
import Gln.GaussianModel.Ramanujan.Field.ScalarExtension
import Gln.GaussianModel.Ramanujan.HardFields.Main
namespace GaussianCohomology
open GaussianFoundations.Laurent RamanujanBound

theorem exists_hard_of_charP (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (R : Type) (_ : OpField R) (_ : Algebra k R), IsHard (lin R) ∧ AlgClosed R := by
  obtain ⟨F, _⟩ := exists_isHard p
  obtain ⟨R, _, _, ⟨j⟩⟩ := F.exists_scalars k
  have := IsHard.map j.toEmb
  exact ⟨AlgClosure R, inferInstance, inferInstance, inferInstance, inferInstance⟩

end GaussianCohomology
