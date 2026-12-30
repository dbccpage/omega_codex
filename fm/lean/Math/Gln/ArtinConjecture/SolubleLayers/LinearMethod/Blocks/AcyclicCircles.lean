import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.AcyclicAnnuli
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem InertiaSubgroupWithElement.exists_cut (hp : p ≠ 2) (U : InertiaSubgroupWithElement K) : ∃ c : ℕ, ∀ (R n : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
    [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) (T : R), U.Near c T ρ → Cut ρ (U.centre T) :=
  (exists_isFrob K).elim fun _ h => Tate.exists_cut hp U h.1

end ArtinSoluble.L.Blk
