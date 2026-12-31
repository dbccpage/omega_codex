import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.SlidingFunctions
import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.SlidingValues
import Gln.GaussianModel.FiniteCovers.Averages.Values.AmbientInstances
import Gln.GaussianModel.FiniteCovers.Shadows.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main

namespace FiniteCoverTheory.Stage
open GaussianFoundations Rigid
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z)

theorem superrigid {M : Frame Z} (h : M.Integral S.T) {𝕜 : Type} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {χ : 𝕜 →+ UnitAddCircle} (f : IsFractional χ) : M.Superrigid S.T χ := by
  have := S.ground.readings
  obtain ⟨R⟩ := SlidingFunctions.nonempty_digits L 2
  have c := Classical.arbitrary (Entropy.Leads R)
  obtain ⟨b, base⟩ : ∃ b, IsBase χ b := f.base.imp fun _ h => ⟨f, h.1, h.2⟩
  obtain ⟨N, n, d, few⟩ := h.slidingFunctions_ae_linearDependent c base
  have : NeZero N := ⟨n⟩
  obtain ⟨𝒮, fin, stable, lim⟩ := exists_space S.T (slidingFunctions₂ χ b N c M S.T) (fun _ m => m.1) few
  refine ⟨𝒮, fin, stable, fun ξ ψ s r => lim ξ ψ s fun e m g φ P => ⟨⟨P.1, P.2⟩, fun u f => ?_⟩⟩
  have t := m.tendsto_atTop
  refine StaysBounded.keeps (ξ := ξ ∘ e) (ψ := ψ ∘ e) ⟨s.1.comp t, fun _ => s.2 _, fun B => (s.3 B).imp fun _ h => h.comp t⟩ c base (fun u => ?_) f P
  obtain ⟨x, C, l, k⟩ := r u
  exact ⟨x ∘ e, C, t.eventually l, fun B ε p => (k B ε p).comp t⟩

end FiniteCoverTheory.Stage
