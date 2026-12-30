import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CuspFormClass

namespace FormsAsCovers.Infinity.True

open NumberField
open Grand (HasField Fld frank fdeg)
open scoped Classical

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)] [NeZero N] {i : 𝓞 (Fld n)}
  {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {w : {w : InfinitePlace (Fld n) // w.IsComplex}}

theorem IsSmoothCusp.isAllowed {μ φ} (h : IsSmoothCusp ι N μ φ) (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) (e : ∀ g a b, (ι g a b).2 w = g a b)
    (bound : ResonantSeries.HasBound ι φ) : IsAllowed ι μ φ := by
  obtain ⟨⟨_, _, _, _, -, -, same⟩, M, dvd, level⟩ := And.intro (Tubes.exists_bases hi two e) h.level
  have := same.complex
  exact .inr (bound.isTempered same.entry rank (ne_zero_of_dvd_ne_zero (NeZero.ne N) dvd) ⟨h.cusp, level⟩ h.derivatives)

end FormsAsCovers.Infinity.True
