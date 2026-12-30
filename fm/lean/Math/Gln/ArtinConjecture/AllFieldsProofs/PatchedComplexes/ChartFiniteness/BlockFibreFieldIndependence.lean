import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.BlockTrivialCoefficients.HomologyBound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

theorem fibre_blk_const {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (A : Set (Pos K))
    (hA : A = ∅ ∨ A = .univ) {M : ℕ} (B : Blk N M K) (le : B.V ⊆ wild p K) {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) :
    ∃ r : ℤ → ℕ, ∀ (k : Type) [Field k] [CharP k p] [Algebra ℤ_[p] k] (n : ℤ),
      Module.Finite k (((chains X (wild p K) (parRel X (wild p K) 1 B) A).obj ((compactInductionFunctor k B.V J).obj (Rep.trivial k J k))).homology n) ∧
      Module.finrank k (((chains X (wild p K) (parRel X (wild p K) 1 B) A).obj ((compactInductionFunctor k B.V J).obj (Rep.trivial k J k))).homology n) ≤ r n :=
  ArtinAllFieldsProofs.BlockHomologyBound.fibre_bound X A hA B le hJ

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
