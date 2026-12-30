import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.TwistMap
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums

open Filter Topology

namespace ArtinSoluble.P.Boundary
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C)

theorem takes_tsum {s : Finset C} (hs : ∀ c ∈ s, B.j.IsIntegralElem c) {y : ℕ → C}
    (hy : ∀ i, y i ∈ Subring.closure (Set.range B.j ∪ s)) (h0 : Tendsto y atTop (𝓝 0)) {m : ℕ} {b : ℕ → B.F}
    (hb : B.Bounded m (Set.range b)) : B.Takes atTop (∑' i, y i • b i) fun n => ∑' i, y i * B.ι n (b i) :=
  Bdry.takes_smul_sum hs hy (Nat.cofinite_eq_atTop ▸ h0) hb

end ArtinSoluble.P.Boundary
