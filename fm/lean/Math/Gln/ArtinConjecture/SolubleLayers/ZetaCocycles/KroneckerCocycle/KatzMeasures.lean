import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.Boxes
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

theorem local_katz (hX : X.mixed = ∅) {Z : Set (n → Af k)} (hZ : X.IsFin Z) {μ t} (hμ : X.IsResidue Z μ)
    (ht : X.HasValues Z μ t) {w : Pl k} (hw : w ∈ X.mult) :
    ∃ ν : AdelicDistribution k p n, IsDist ν ∧ ∀ x m, m ≠ 0 → coset (insert w X.conn) x m ⊆ Z → ∀ e,
      ν (X.test x m e) = X.per e * t (X.frac (schwartz (insert w X.conn) x m) e) :=
  (Katz.exists_measure hX hZ (Katz.tamely X hw) hμ ht).imp fun ν h => ⟨h.1, fun x m m0 le e => by
    rw [h.2 x m m0, schwartz, indicator_indicator, inter_eq_right.2 le]⟩

end ArtinSoluble.Z.K
