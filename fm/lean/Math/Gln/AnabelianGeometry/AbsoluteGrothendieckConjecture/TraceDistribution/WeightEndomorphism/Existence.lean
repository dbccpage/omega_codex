import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.ExistenceUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.Assembly

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem Exists_thm (hE1 : E1_Cut p) : TraceOperatorsExist p := by
  intro F _ _ _ _ _ _ φ E m hCore _ N hNn hN d
  obtain ⟨j0, hT⟩ := hCore.2.2.2.1 N hN hNn
  obtain ⟨j1, W, hK⟩ := hCore.2.2.2.2 N hN
  have hK' : Kills p φ E N (j0 + j1) W := by
    rw [add_comm]; exact kills_level_add p φ hCore.1 E hCore.2.2.1 N j1 W hK j0
  obtain ⟨D, hD, -⟩ := existsUnique_isWeightEndomorphism_of_injective p N hN φ hCore.1 E (hE1 E hCore.2.2.1).1 (j0 + j1) W hK'
  obtain ⟨c, hc, -⟩ := C1_thm p F N hN d (normalizer_of_normal N hNn d)
  exact ⟨j0 + j1, W, D, c, triv_pow_prime_pow_add p φ N j0 j1 hT, hK', hD, hc⟩

end
end AbsoluteGrothendieck.SecondMomentModules
