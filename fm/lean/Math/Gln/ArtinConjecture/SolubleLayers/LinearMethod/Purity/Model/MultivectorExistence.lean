import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.PointDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Main
namespace ArtinSoluble.L.Purity₂.Mod
open Fam Multivectors
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem hasMu {L : LimitField p} (le : L ≤ D.K) : Deep.HasMu L.toSubgroup := fun g m => by
  have : (eps p g : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
    rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [D.eps_K g (le m)]
  rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this

end ArtinSoluble.L.Purity₂.Mod
