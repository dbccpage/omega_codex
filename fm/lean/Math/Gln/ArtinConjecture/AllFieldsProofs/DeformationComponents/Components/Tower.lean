import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RootTowerDegrees.Tower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5a_tower : ST.towerUniformizerBinomialIrreducible (p := p) := by
  intro C E hE
  have hN : 0 < C.N := C.prime.pos
  let π : ℕ → PadicAlgCl p := fun n => Nat.rec (p : PadicAlgCl p)
    (fun _ x => Classical.choose (IsAlgClosed.exists_pow_nat_eq x hN)) n
  have hπ : ∀ j, π (j + 1) ^ C.N = π j := fun j => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (π j) hN)
  have h2 : C.N ≠ 2 := by have := C.two_le; show 2 * C.b + 1 ≠ 2; omega
  have : FiniteDimensional ℚ_[p] (UnramifiedQuadraticBase C) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  exact ⟨π, rfl, hπ, ArtinAllFieldsProofs.CompatibleRootTower.exists_level C.prime h2 π rfl hπ E (UnramifiedQuadraticBase C)⟩

end ArtinAllFieldsProofs.CrystallinePath
