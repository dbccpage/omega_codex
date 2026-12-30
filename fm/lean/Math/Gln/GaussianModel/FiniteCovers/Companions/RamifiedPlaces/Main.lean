import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.Levels
import Gln.GaussianModel.FiniteCovers.Averages.Values.AmbientInstances
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Motives Filter

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ℓ : ℕ} [Fact ℓ.Prime]

theorem unramified {S : Stage L Z} (B : Box S.T ℓ) : ∀ᶠ p : Nat.Primes in cofinite, ∀ τ ∈ inertia p, B.act τ = 1 := B.unramified_of fun Z' _ q => by
  obtain ⟨ι, i⟩ := S.exists_infinite
  obtain ⟨L', _, _, _, P, e, r⟩ := S.exists_plane q (Linear.lie Z') (q.hom.comp (ι.comp toWeil)) fun u => (q.pos_hom _).trans (i.pos_toWeil u)
  have := r.hasInfinity ⟨q.hom.comp ι, funext r.cls ▸ Stage.completes_cls i (P.eventually_good.mono fun p => (r.good_iff p).1), e⟩
  exact ⟨P.ι, r.energy ▸ P.noDiffusion⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
