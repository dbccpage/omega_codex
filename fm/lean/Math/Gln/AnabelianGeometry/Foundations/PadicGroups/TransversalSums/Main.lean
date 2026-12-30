import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.InductionStep
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.BaseCase

noncomputable section

open Classical

namespace PadicSections.G.TransversalSumsMain

open PadicSections.G.Mv PadicSections.G.CommutingOperators PadicSections.G.OperatorInductionStep PadicSections.G.TransversalSumsBaseCase

theorem transversal_sum_statement_holds : PadicModuleTowerStatement := by
  intro l _ r hr Y Z _ _ _ _ _ _ _ _ α β ν py pz uz e W' W τ hα1 hβ1 hν hpy hνp htr hnd hinv hadj
    hW' hW hW'l hWl hpy0 huz hτ hτν
  have hQ : ∀ L : List (Multiplicative (Fin r → ℤ_[l])), (∀ t ∈ L, t ≠ 1) →
      (∀ m, ∀ w' ∈ W' m, ∀ w ∈ W m, e m (ν m (th (α m) L w')) w = 0) →
      ∀ m, ∀ w' ∈ W' m, ∀ w ∈ W m, e m (ν m w') w = 0 := by
    intro L
    induction L with
    | nil =>
      intro _ h m w' hw' w hw
      simpa [th] using h m w' hw' w hw
    | cons t L ih =>
      intro hL h
      exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
        (step Y Z α β ν py pz uz e W' W hν hpy hνp htr hinv hadj hW' hW'l hWl t
          (hL t (by simp)) L h)
  refine base hr Y Z α β ν py pz uz e W' W hβ1 hν hνp htr hnd hinv hW' hW hpy0 huz
    (hQ τ ?_ ?_)
  · intro t ht h1
    exact hτ (h1 ▸ ht)
  · intro m w' _ w _
    have h2 := LinearMap.congr_fun (hτν m) w'
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h2
    simp [th, h2]

end PadicSections.G.TransversalSumsMain
