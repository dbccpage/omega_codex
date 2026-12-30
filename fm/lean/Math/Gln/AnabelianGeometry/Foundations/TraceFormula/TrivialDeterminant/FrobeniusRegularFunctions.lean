import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem frobeniusPreservesRegularOff_holds : FrobeniusPreservesRegularOff := by
  intro k F _ _ _ _ p a s C _ S hSst r hr V hV
  have h1 : r ∈ (HPlace.push s V).1 := hr _ (by rw [hSst]; exact hV)
  have h2 : s.σ.symm r ∈ V.1 := by
    simpa [HPlace.push, ValuationSubring.mem_comap] using h1
  unfold grdFr
  rw [one_mul]
  exact pow_mem h2 _

end G
end PadicSections
