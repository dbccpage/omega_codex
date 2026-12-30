import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.MatrixSpace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CayleyIdentity.HighestWeight
namespace ArtinSoluble.L.BerkovichSpaces
open Loc
variable {p : ℕ} [Fact p.Prime] {N : ℕ} (𝒱 : Weight N)
theorem isGreatest_high : IsGreatest (Set.range 𝒱.wt) (high 𝒱) := by
  have : high 𝒱 = 𝒱.wt ⟨0, CayleyIdentity.pos 𝒱⟩ := by
    rw [high, CayleyIdentity.sup_highestWeight, add_comm]; exact (𝒱.highestWeightEq _).trans (add_zero _)
  rw [this]
  exact ⟨⟨_, rfl⟩, Set.forall_mem_range.2 fun i => 𝒱.anti.antitone (Nat.zero_le i.1)⟩
theorem eval_coPoly (u v : 𝒱.d) (g : GL (Fin N) ℂ_[p]) :
    MvPolynomial.eval (fun i => g i.1 i.2) (coPoly p 𝒱 u v) = 𝒱.ρ (g⁻¹).1 u v * g.1.det ^ Finset.univ.sup 𝒱.hw :=
  Classical.epsilon_spec ((CayleyIdentity.exists_coPoly ℂ_[p] 𝒱 u v 0).imp fun _ => And.left) g
end ArtinSoluble.L.BerkovichSpaces
