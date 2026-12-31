import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology.CupProduct
open Filter Topology
namespace ArtinSoluble.L.Crys.Site
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ : S.X} {i : ν}

theorem exists_basis (h : χ ∈ S.clean) {b : S.β} (k : ∃ g, χ (S.π b.1 g) * S.ψ₀ b g ≠ S.eps (S.π b.1 g)) :
    Nonempty (S.Basis b χ) := Loc.basis h k

theorem Special.exists_coll (h : S.Special i χ) (P : BallNeighbourhood χ) : Nonempty (S.Coll i P) := Loc.coll P h

theorem Special.exists_coll' (h : S.Special i χ) (P : BallNeighbourhood χ) : ∃ K : S.Coll i P, ∀ᶠ χ in P.ballZariskiNhds, χ ∈ S.gen → ∃ k, K.t k χ ≠ 0 :=
  (Loc.coll' P h).imp fun _ => .of_forall

end ArtinSoluble.L.Crys.Site
