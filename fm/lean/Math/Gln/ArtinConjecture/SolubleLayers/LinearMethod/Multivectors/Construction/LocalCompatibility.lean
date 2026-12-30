import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.LocalImage
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.MultivectorExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.BlochKatoExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeFormExistence
namespace ArtinSoluble.L.Multivectors
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {W : Basic} {𝒱 : Weight W.N}

theorem exists_local (hp : 7 ≤ p) (h𝒱 : 𝒱.IsBasic W) {F : Model 𝔈 K} (vec : Vec.Vectors F 𝒱) :
    ∃ (Fr : Blk.Frame K) (Bd : Blk.Bd Fr), Lands F 𝒱 Fr ∧ Balanced W F Fr vec.u Bd := by
  obtain ⟨Λ, -⟩ := exists_legs F (Classical.arbitrary _)
  obtain ⟨Fr, -, h⟩ := BerkovichSpaces.exists_multivector Λ (by omega)
  obtain ⟨D⟩ := Blk.nonempty_bd (by omega) Fr
  exact ⟨Fr, D, lands h𝒱 (h _ 𝒱), BalancedPairs.balanced hp h𝒱 vec D (BalancedPairs.scales (h 1 .one) hp D)⟩

end ArtinSoluble.L.Multivectors
