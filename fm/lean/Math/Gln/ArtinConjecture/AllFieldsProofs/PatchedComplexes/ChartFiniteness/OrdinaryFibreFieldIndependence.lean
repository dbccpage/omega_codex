import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.PrimeFieldChains.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem fibre_const (X : Side p K) (A : Set (Pos K)) (hA : A = ∅ ∨ A = .univ) :
    ∃ r : ℤ → ℕ, ∀ (k : Type) [Field k] [CharP k p] [Algebra ℤ_[p] k] (n : ℤ),
      Module.Finite k (((chains X (wild p K) (idRel N k (wild p K)) A).obj (ps X (wild p K) (1 : Fin N → (Af K)ˣ →* kˣ))).homology n) ∧
      Module.finrank k (((chains X (wild p K) (idRel N k (wild p K)) A).obj (ps X (wild p K) (1 : Fin N → (Af K)ˣ →* kˣ))).homology n) ≤ r n :=
  ArtinAllFieldsProofs.OrdinaryChainsPrimeField.fibre_const' X A hA

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
